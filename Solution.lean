module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

public section

namespace Vsemirnov

/-- Initial value at index zero. -/
def A0 : Int := 106276436867
/-- Initial value at index one. -/
def A1 : Int := 35256392432

/-- Initial value of the alternating quadratic invariant. -/
def C : Int := A1^2 - A0*A1 - A0^2

/-- Fibonacci-like sequence with the indicated initial values. -/
def A (n : Nat) : Int :=
  (Nat.rec (motive := fun _ => Int × Int)
    (A0, A1)
    (fun _ p => (p.2, p.2 + p.1))
    n).1

/-- Quadratic invariant evaluated at consecutive sequence terms. -/
def Q (n : Nat) : Int :=
  (A (n+1))^2 - (A (n+1)) * (A n) - (A n)^2

@[simp]
theorem A_rec (n : Nat) : A (n+2) = A (n+1) + A n := by
  rfl

theorem C_value : C = -13798591590283874491609 := by
  unfold C A0 A1
  norm_num

theorem Q_succ_neg (n : Nat) : Q (n+1) = - Q n := by
  unfold Q
  rw [A_rec n]
  ring

theorem Q_zero : Q 0 = C := by
  unfold Q C A A0 A1
  norm_num

theorem Q_closed (n : Nat) : Q n = C * (-1 : Int)^n := by
  induction n with
  | zero =>
      rw [Q_zero]
      norm_num
  | succ n ih =>
      rw [Q_succ_neg n, ih]
      rw [pow_succ]
      ring

theorem completed_square_identity (n : Nat) :
    (2 * A (n+1) - A n)^2 =
      5 * (A n)^2 + 4 * C * (-1 : Int)^n := by
  have h := Q_closed n
  unfold Q at h
  nlinarith

/-! The following proof converts the finite modular certificates to
integer nonexistence statements, using kernel-checkable arithmetic. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem periodic_pow {R : Type*} [Monoid R]
    (b : R) (k M r : Nat) (hr : k % M = r) (hp : b ^ M = 1) :
    b ^ k = b ^ r := by
  calc
    b ^ k = b ^ (k % M + M * (k / M)) :=
      congrArg (fun e : Nat => b ^ e) (Nat.mod_add_div k M).symm
    _ = b ^ (k % M) := by rw [pow_add, pow_mul, hp, one_pow, mul_one]
    _ = b ^ r := by rw [hr]

private theorem modular_obstruction (ell M r k target : Nat) [NeZero ell]
    (p c z : Int) (hr : k % M = r)
    (hp : ((p : ZMod ell)^2)^M = 1)
    (hv : ((5 : ZMod ell) * ((p : ZMod ell)^2)^r + (c : ZMod ell)).val = target)
    (hn : ∀ t : Fin ell, t.val * t.val % ell ≠ target)
    (h : z^2 = 5 * (p^2)^k + c) : False := by
  have hz : (z : ZMod ell)^2 =
      5 * ((p : ZMod ell)^2)^k + (c : ZMod ell) := by
    have hc := congrArg (fun a : Int => (a : ZMod ell)) h
    push_cast at hc
    exact hc
  rw [periodic_pow ((p : ZMod ell)^2) k M r hr hp] at hz
  have hval : ((z : ZMod ell)^2).val =
      ((5 : ZMod ell) * ((p : ZMod ell)^2)^r + (c : ZMod ell)).val :=
    congrArg (fun x : ZMod ell => x.val) hz
  rw [pow_two, ZMod.val_mul, hv] at hval
  exact hn ⟨(z : ZMod ell).val, ZMod.val_lt _⟩ hval

/-- Modular exclusion for p = 2, index parity 0, and every natural exponent. -/
theorem no_square_2_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((2 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize hr : k % 5 = r at hk
  interval_cases r
  · exact modular_obstruction 11 5 0 k 6 2 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 5 1 k 10 2 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 5 2 k 15 2 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 5 3 k 2 2 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 5 4 k 6 2 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 2, index parity 1, and every natural exponent. -/
theorem no_square_2_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((2 : Int)^2)^k + (55194366361135497966436 : Int) := by
  intro h
  have hk : k % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize hr : k % 10 = r at hk
  interval_cases r
  · exact modular_obstruction 41 10 0 k 13 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 1 k 23 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 2 k 21 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 3 k 13 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 4 k 12 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 41 10 5 k 3 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 6 k 23 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 7 k 21 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 8 k 13 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 10 9 k 12 2 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 3, index parity 1, and every natural exponent. -/
theorem no_square_3_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((3 : Int)^2)^k + (55194366361135497966436 : Int) := by
  intro h
  have hk : k % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize hr : k % 3 = r at hk
  interval_cases r
  · exact modular_obstruction 7 3 0 k 6 3 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 13 3 1 k 11 3 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 13 3 2 k 7 3 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 5, index parity 0, and every natural exponent. -/
theorem no_square_5_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((5 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize hr : k % 9 = r at hk
  interval_cases r
  · exact modular_obstruction 19 9 0 k 10 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 1 k 29 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 2 k 14 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 3 k 2 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 4 k 29 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 5 k 22 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 6 k 3 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 7 k 12 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 8 k 22 5 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 7, index parity 1, and every natural exponent. -/
theorem no_square_7_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((7 : Int)^2)^k + (55194366361135497966436 : Int) := by
  intro h
  have hk : k % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize hr : k % 5 = r at hk
  interval_cases r
  · exact modular_obstruction 191 5 0 k 176 7 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 5 1 k 2 7 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 191 5 2 k 143 7 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 5 3 k 8 7 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 191 5 4 k 175 7 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 11, index parity 0, and every natural exponent. -/
theorem no_square_11_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((11 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize hr : k % 3 = r at hk
  interval_cases r
  · exact modular_obstruction 19 3 0 k 10 11 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 3 1 k 2 11 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 3 2 k 3 11 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 17, index parity 0, and every natural exponent. -/
theorem no_square_17_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((17 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize hr : k % 5 = r at hk
  interval_cases r
  · exact modular_obstruction 11 5 0 k 6 17 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 71 5 1 k 14 17 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 5 2 k 2 17 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 71 5 3 k 46 17 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 5 4 k 10 17 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 19, index parity 0, and every natural exponent. -/
theorem no_square_19_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((19 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize hr : k % 4 = r at hk
  interval_cases r
  · exact modular_obstruction 17 4 0 k 7 19 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 17 4 1 k 5 19 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 17 4 2 k 14 19 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 181 4 3 k 57 19 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 23, index parity 1, and every natural exponent. -/
theorem no_square_23_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((23 : Int)^2)^k + (55194366361135497966436 : Int) := by
  intro h
  have hk : k % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize hr : k % 3 = r at hk
  interval_cases r
  · exact modular_obstruction 79 3 0 k 63 23 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 79 3 1 k 17 23 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 79 3 2 k 15 23 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 31, index parity 0, and every natural exponent. -/
theorem no_square_31_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((31 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize hr : k % 3 = r at hk
  interval_cases r
  · exact modular_obstruction 19 3 0 k 10 31 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 3 1 k 3 31 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 3 2 k 2 31 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 41, index parity 0, and every natural exponent. -/
theorem no_square_41_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((41 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 18 < 18 := Nat.mod_lt _ (by decide)
  generalize hr : k % 18 = r at hk
  interval_cases r
  · exact modular_obstruction 109 18 0 k 86 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 397 18 1 k 320 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 2 k 13 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 3 k 33 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 109 18 4 k 69 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 5 k 7 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 6 k 21 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 397 18 7 k 182 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 397 18 8 k 94 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 109 18 9 k 76 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 109 18 10 k 69 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 11 k 13 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 12 k 33 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 397 18 13 k 254 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 14 k 7 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 73 18 15 k 21 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 109 18 16 k 69 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 397 18 17 k 13 41 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 47, index parity 1, and every natural exponent. -/
theorem no_square_47_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((47 : Int)^2)^k + (55194366361135497966436 : Int) := by
  intro h
  have hk : k % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize hr : k % 2 = r at hk
  interval_cases r
  · exact modular_obstruction 17 2 0 k 3 47 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 17 2 1 k 10 47 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 61, index parity 0, and every natural exponent. -/
theorem no_square_61_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((61 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize hr : k % 9 = r at hk
  interval_cases r
  · exact modular_obstruction 19 9 0 k 10 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 7 9 1 k 5 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 2 k 12 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 3 k 3 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 7 9 4 k 5 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 97 9 5 k 42 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 6 k 2 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 7 9 7 k 5 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 97 9 8 k 42 61 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 107, index parity 0, and every natural exponent. -/
theorem no_square_107_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((107 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize hr : k % 3 = r at hk
  interval_cases r
  · exact modular_obstruction 19 3 0 k 10 107 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 3 1 k 3 107 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 3 2 k 2 107 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 181, index parity 0, and every natural exponent. -/
theorem no_square_181_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((181 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize hr : k % 9 = r at hk
  interval_cases r
  · exact modular_obstruction 19 9 0 k 10 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 1 k 29 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 2 k 22 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 3 k 3 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 4 k 14 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 5 k 12 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 19 9 6 k 2 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 7 k 29 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 31 9 8 k 22 181 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 541, index parity 0, and every natural exponent. -/
theorem no_square_541_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((541 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 1 < 1 := Nat.mod_lt _ (by decide)
  generalize hr : k % 1 = r at hk
  interval_cases r
  · exact modular_obstruction 271 1 0 k 132 541 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 1103, index parity 1, and every natural exponent. -/
theorem no_square_1103_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((1103 : Int)^2)^k + (55194366361135497966436 : Int) := by
  intro h
  have hk : k % 1 < 1 := Nat.mod_lt _ (by decide)
  generalize hr : k % 1 = r at hk
  interval_cases r
  · exact modular_obstruction 23 1 0 k 11 1103 (55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-- Modular exclusion for p = 2521, index parity 0, and every natural exponent. -/
theorem no_square_2521_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((2521 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  intro h
  have hk : k % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize hr : k % 10 = r at hk
  interval_cases r
  · exact modular_obstruction 11 10 0 k 6 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 10 1 k 10 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 61 10 2 k 37 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 10 3 k 2 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 41 10 4 k 13 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 10 5 k 6 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 10 6 k 10 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 61 10 7 k 37 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 11 10 8 k 2 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h
  · exact modular_obstruction 41 10 9 k 12 2521 (-55194366361135497966436 : Int) z hr
      (by decide) (by decide) (by decide) h

/-! ## Sequence-level results for the Vsemirnov covering system -/

/-- The Fibonacci-like sequence with integer initial terms `a` and `b`,
    evaluated at natural index `n`. -/
def fibLike (a b : Int) (n : Nat) : Int :=
  (Nat.rec (motive := fun _ => Int × Int)
    (a, b)
    (fun _ s => (s.2, s.2 + s.1))
    n).1

/-- Compatibility with all seventeen Vsemirnov covering triples.
    For every natural index `n`, each congruence implies divisibility
    by its associated prime. -/
def Compatible (a b : Int) : Prop :=
  ∀ n : Nat,
    (n % 4 = 3 → (3 : Int) ∣ fibLike a b n) ∧
    (n % 3 = 1 → (2 : Int) ∣ fibLike a b n) ∧
    (n % 5 = 4 → (5 : Int) ∣ fibLike a b n) ∧
    (n % 8 = 5 → (7 : Int) ∣ fibLike a b n) ∧
    (n % 9 = 2 → (17 : Int) ∣ fibLike a b n) ∧
    (n % 10 = 6 → (11 : Int) ∣ fibLike a b n) ∧
    (n % 16 = 9 → (47 : Int) ∣ fibLike a b n) ∧
    (n % 18 = 14 → (19 : Int) ∣ fibLike a b n) ∧
    (n % 15 = 12 → (61 : Int) ∣ fibLike a b n) ∧
    (n % 24 = 17 → (23 : Int) ∣ fibLike a b n) ∧
    (n % 36 = 8 → (107 : Int) ∣ fibLike a b n) ∧
    (n % 30 = 0 → (31 : Int) ∣ fibLike a b n) ∧
    (n % 48 = 33 → (1103 : Int) ∣ fibLike a b n) ∧
    (n % 90 = 80 → (181 : Int) ∣ fibLike a b n) ∧
    (n % 20 = 18 → (41 : Int) ∣ fibLike a b n) ∧
    (n % 90 = 62 → (541 : Int) ∣ fibLike a b n) ∧
    (n % 60 = 48 → (2521 : Int) ∣ fibLike a b n)


/-- The recurrence holds definitionally for the explicit pair recursor. -/
private theorem fibLike_rec (a b : Int) (n : Nat) :
    fibLike a b (n+2) = fibLike a b (n+1) + fibLike a b n := by
  rfl

/-- Returning to the initial pair modulo `p` propagates through the recurrence. -/
private theorem mod_shift (a b : Int) (p P : Nat)
    (h0 : (fibLike a b P : ZMod p) = (a : ZMod p))
    (h1 : (fibLike a b (P+1) : ZMod p) = (b : ZMod p)) :
    ∀ n : Nat,
      (fibLike a b (P+n) : ZMod p) = (fibLike a b n : ZMod p) ∧
      (fibLike a b (P+n+1) : ZMod p) = (fibLike a b (n+1) : ZMod p) := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change (fibLike a b (P+n+2) : ZMod p) = (fibLike a b (n+2) : ZMod p)
      rw [fibLike_rec a b (P+n), fibLike_rec a b n]
      simp only [Int.cast_add, ih.1, ih.2]

/-- A certified return period reduces any index to a bounded residue. -/
private theorem mod_reduce (a b : Int) (p P : Nat)
    (h0 : (fibLike a b P : ZMod p) = (a : ZMod p))
    (h1 : (fibLike a b (P+1) : ZMod p) = (b : ZMod p)) (n : Nat) :
    (fibLike a b n : ZMod p) = (fibLike a b (n % P) : ZMod p) := by
  have hmul : ∀ t : Nat,
      (fibLike a b (P*t + n % P) : ZMod p) =
        (fibLike a b (n % P) : ZMod p) := by
    intro t
    induction t with
    | zero => simp only [Nat.mul_zero, Nat.zero_add]
    | succ t ih =>
        have hidx : P * (t+1) + n % P = P + (P*t + n % P) := by
          rw [Nat.mul_succ]
          omega
        rw [hidx, (mod_shift a b p P h0 h1 (P*t + n % P)).1, ih]
  have hidx : P * (n / P) + n % P = n := by
    simpa only [Nat.add_comm] using Nat.mod_add_div n P
  calc
    (fibLike a b n : ZMod p) =
        (fibLike a b (P*(n/P) + n%P) : ZMod p) :=
      congrArg (fun i : Nat => (fibLike a b i : ZMod p)) hidx.symm
    _ = (fibLike a b (n % P) : ZMod p) := hmul (n/P)

/-- A finite modular check implies the full divisibility claim for a covering
    triple `(p,m,r)`, when `m` divides a certified state period `P`. -/
private theorem triple_from_period (a b : Int) (p m r P : Nat)
    (hP : 0 < P) (hm : m ∣ P)
    (h0 : (fibLike a b P : ZMod p) = (a : ZMod p))
    (h1 : (fibLike a b (P+1) : ZMod p) = (b : ZMod p))
    (hfinite : ∀ i : Fin P, i.val % m = r →
      (fibLike a b i.val : ZMod p) = 0)
    (n : Nat) (hn : n % m = r) : (p : Int) ∣ fibLike a b n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (fibLike a b n) p).mp
  rw [mod_reduce a b p P h0 h1 n]
  apply hfinite ⟨n % P, Nat.mod_lt n hP⟩
  change n % P % m = r
  rw [Nat.mod_mod_of_dvd n hm, hn]

/-- A prime divisor of a positive power of a prime is its base. -/
private theorem prime_base_of_dvd {p q k : Nat}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : (p : Int) ∣ (q : Int)^k) :
    q = p := by
  have hd' : (p : Int) ∣ ((q^k : Nat) : Int) := by
    simpa only [Nat.cast_pow] using hd
  have hpq : p ∣ q := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hd')
  exact (hq.dvd_iff_eq hp.ne_one).mp hpq

/-- Reduce the sign in the alternating invariant to the parity of the index. -/
private theorem sign_of_parity (n r : Nat) (hr : n % 2 = r) :
    (-1 : Int)^n = (-1 : Int)^r :=
  periodic_pow (-1 : Int) n 2 r hr (by decide)

private theorem constant_even : 4*C*(-1 : Int)^0 = -55194366361135497966436 := by
  norm_num [C_value]

private theorem constant_odd : 4*C*(-1 : Int)^1 = 55194366361135497966436 := by
  norm_num [C_value]

/-- Combine a covering divisor, an index parity, and a modular obstruction. -/
private theorem exclude_with_obstruction (n p q k r : Nat)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : (p : Int) ∣ A n)
    (hr : n % 2 = r)
    (hobs : ∀ t : Nat, ∀ z : Int,
      z^2 ≠ 5*((p : Int)^2)^t + 4*C*(-1 : Int)^r) :
    A n ≠ (q : Int)^k := by
  intro he
  have hd' : (p : Int) ∣ (q : Int)^k := by rw [← he]; exact hd
  have hqp : q = p := prime_base_of_dvd hp hq hd'
  subst q
  have hpow : ((p : Int)^k)^2 = ((p : Int)^2)^k := by
    calc
      ((p : Int)^k)^2 = (p : Int)^(k*2) := (pow_mul _ _ _).symm
      _ = (p : Int)^(2*k) := by rw [Nat.mul_comm k 2]
      _ = ((p : Int)^2)^k := pow_mul _ _ _
  have hs := completed_square_identity n
  rw [he, hpow, sign_of_parity n r hr] at hs
  exact hobs k (2 * A (n+1) - (p : Int)^k) hs

/-- An eligible index has at least one covering prime with a certified
    modular obstruction for its parity. -/
private def Eligible (n : Nat) : Prop :=
  (n % 3 = 1 ∧ n % 2 = 0) ∨
  (n % 3 = 1 ∧ n % 2 = 1) ∨
  (n % 4 = 3 ∧ n % 2 = 1) ∨
  (n % 5 = 4 ∧ n % 2 = 0) ∨
  (n % 8 = 5 ∧ n % 2 = 1) ∨
  (n % 10 = 6 ∧ n % 2 = 0) ∨
  (n % 9 = 2 ∧ n % 2 = 0) ∨
  (n % 18 = 14 ∧ n % 2 = 0) ∨
  (n % 24 = 17 ∧ n % 2 = 1) ∨
  (n % 30 = 0 ∧ n % 2 = 0) ∨
  (n % 20 = 18 ∧ n % 2 = 0) ∨
  (n % 16 = 9 ∧ n % 2 = 1) ∨
  (n % 15 = 12 ∧ n % 2 = 0) ∨
  (n % 36 = 8 ∧ n % 2 = 0) ∨
  (n % 90 = 80 ∧ n % 2 = 0) ∨
  (n % 90 = 62 ∧ n % 2 = 0) ∨
  (n % 48 = 33 ∧ n % 2 = 1) ∨
  (n % 60 = 48 ∧ n % 2 = 0)

/-- The 720 bounded residue classes all have an eligible covering prime. -/
private theorem eligible_finite : ∀ i : Fin 720, Eligible i.val := by
  unfold Eligible
  decide

/-- Coverage for all indices, by reduction modulo the common period 720. -/
private theorem all_eligible (n : Nat) : Eligible n := by
  have h := eligible_finite ⟨n % 720, Nat.mod_lt n (by decide)⟩
  change Eligible (n % 720) at h
  simp only [Eligible,
    Nat.mod_mod_of_dvd n (by decide : 2 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 3 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 5 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 9 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 10 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 15 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 16 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 18 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 20 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 24 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 30 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 36 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 48 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 60 ∣ 720),
    Nat.mod_mod_of_dvd n (by decide : 90 ∣ 720)] at h
  exact h

/-- Vsemirnov's original pair satisfies all seventeen covering conditions
    at every natural index. -/
theorem original_compatible : Compatible A0 A1 := by
  intro n
  refine ⟨?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · exact triple_from_period A0 A1 3 4 3 8
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 2 3 1 3
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 5 5 4 20
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 7 8 5 16
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 17 9 2 36
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 11 10 6 10
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 47 16 9 32
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 19 18 14 18
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 61 15 12 60
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 23 24 17 48
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 107 36 8 72
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 31 30 0 30
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 1103 48 33 96
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 181 90 80 90
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 41 20 18 40
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 541 90 62 90
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period A0 A1 2521 60 48 120
      (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- Theorem 2 of Cammarasana's manuscript: for every natural index `n`,
    prime `p` and positive natural exponent `k`, the original Vsemirnov
    sequence term is different from the integer power `p^k`. -/
theorem prime_power_free (n p k : Nat) (hp : Nat.Prime p) (hk : 0 < k) :
    A n ≠ (p : Int)^k := by
  have hc := original_compatible
  unfold Compatible at hc
  rcases hc n with ⟨d3, d2, d5, d7, d17, d11, d47, d19, d61, d23, d107, d31, d1103, d181, d41, d541, d2521⟩
  have h := all_eligible n
  unfold Eligible at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · apply exclude_with_obstruction n 2 p k 0 (by norm_num) hp (d2 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_2_even t z
  · apply exclude_with_obstruction n 2 p k 1 (by norm_num) hp (d2 h.1) h.2
    intro t z
    rw [constant_odd]
    exact no_square_2_odd t z
  · apply exclude_with_obstruction n 3 p k 1 (by norm_num) hp (d3 h.1) h.2
    intro t z
    rw [constant_odd]
    exact no_square_3_odd t z
  · apply exclude_with_obstruction n 5 p k 0 (by norm_num) hp (d5 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_5_even t z
  · apply exclude_with_obstruction n 7 p k 1 (by norm_num) hp (d7 h.1) h.2
    intro t z
    rw [constant_odd]
    exact no_square_7_odd t z
  · apply exclude_with_obstruction n 11 p k 0 (by norm_num) hp (d11 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_11_even t z
  · apply exclude_with_obstruction n 17 p k 0 (by norm_num) hp (d17 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_17_even t z
  · apply exclude_with_obstruction n 19 p k 0 (by norm_num) hp (d19 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_19_even t z
  · apply exclude_with_obstruction n 23 p k 1 (by norm_num) hp (d23 h.1) h.2
    intro t z
    rw [constant_odd]
    exact no_square_23_odd t z
  · apply exclude_with_obstruction n 31 p k 0 (by norm_num) hp (d31 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_31_even t z
  · apply exclude_with_obstruction n 41 p k 0 (by norm_num) hp (d41 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_41_even t z
  · apply exclude_with_obstruction n 47 p k 1 (by norm_num) hp (d47 h.1) h.2
    intro t z
    rw [constant_odd]
    exact no_square_47_odd t z
  · apply exclude_with_obstruction n 61 p k 0 (by norm_num) hp (d61 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_61_even t z
  · apply exclude_with_obstruction n 107 p k 0 (by norm_num) hp (d107 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_107_even t z
  · apply exclude_with_obstruction n 181 p k 0 (by norm_num) hp (d181 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_181_even t z
  · apply exclude_with_obstruction n 541 p k 0 (by norm_num) hp (d541 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_541_even t z
  · apply exclude_with_obstruction n 1103 p k 1 (by norm_num) hp (d1103 h.1) h.2
    intro t z
    rw [constant_odd]
    exact no_square_1103_odd t z
  · apply exclude_with_obstruction n 2521 p k 0 (by norm_num) hp (d2521 h.1) h.2
    intro t z
    rw [constant_even]
    exact no_square_2521_even t z

/-- A number with a simple prime factor, different from that prime itself,
    is not a positive prime power. -/
private theorem no_power_of_simple_factor (x : Int) (p : Nat)
    (hp : Nat.Prime p) (hd : (p : Int) ∣ x)
    (hs : ¬ (p : Int)^2 ∣ x) (hne : x ≠ (p : Int)) :
    ∀ q k : Nat, Nat.Prime q → 0 < k → x ≠ (q : Int)^k := by
  intro q k hq hk he
  have hd' : (p : Int) ∣ (q : Int)^k := by rw [← he]; exact hd
  have hqp : q = p := prime_base_of_dvd hp hq hd'
  subst q
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => exact hne (by simpa only [Nat.succ_eq_add_one, Nat.zero_add, pow_one] using he)
      | succ k =>
          apply hs
          refine ⟨(p : Int)^k, ?_⟩
          calc
            x = (p : Int)^(2+k) := by
              rw [show 2 + k = k + 1 + 1 by omega]
              exact he
            _ = (p : Int)^2 * (p : Int)^k := pow_add _ _ _

private theorem counterexample_compatible : Compatible 7249620560807790314349634525271 4900861205720310052063959292046 := by
  intro n
  refine ⟨?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 3 4 3 8
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 2 3 1 3
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 5 5 4 20
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 7 8 5 16
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 17 9 2 36
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 11 10 6 10
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 47 16 9 32
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 19 18 14 18
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 61 15 12 60
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 23 24 17 48
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 107 36 8 72
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 31 30 0 30
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 1103 48 33 96
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 181 90 80 90
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 41 20 18 40
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 541 90 62 90
      (by decide) (by decide) (by decide) (by decide) (by decide) n
  · exact triple_from_period 7249620560807790314349634525271 4900861205720310052063959292046 2521 60 48 120
      (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- Theorem 4 of Cammarasana's manuscript: there is a positive coprime
    pair of natural initial values, neither a prime power, compatible with
    the same seventeen covering conditions, whose term at index 22 is 2^117. -/
theorem covering_counterexample :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      (∀ p k : Nat, Nat.Prime p → 0 < k → (a : Int) ≠ (p : Int)^k) ∧
      (∀ p k : Nat, Nat.Prime p → 0 < k → (b : Int) ≠ (p : Int)^k) ∧
      Compatible (a : Int) (b : Int) ∧
      fibLike (a : Int) (b : Int) 22 = (2 : Int)^117 := by
  refine ⟨7249620560807790314349634525271, 4900861205720310052063959292046,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact no_power_of_simple_factor 7249620560807790314349634525271 29
      (by norm_num) (by decide) (by decide) (by decide)
  · exact no_power_of_simple_factor 4900861205720310052063959292046 2
      (by norm_num) (by decide) (by decide) (by decide)
  · exact counterexample_compatible
  · decide

end Vsemirnov
