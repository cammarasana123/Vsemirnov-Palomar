module

public import Mathlib.Data.ZMod.Basic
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

end Vsemirnov
