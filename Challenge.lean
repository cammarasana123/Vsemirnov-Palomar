module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

public section

/-! # Prime-power-freeness and a counterexample for Vsemirnov's covering system
The initial values are those of Vsemirnov (2004). The completed-square
identity and eighteen integer square exclusions supply the modular obstruction
part of the argument. Each exclusion quantifies over a natural exponent k and
integer z; even/odd refers to the sequence-index parity.
The sequence-level declarations state the full compatibility and prime-power
exclusion for the original pair and the existence of a positive coprime
compatible pair whose initial terms are not prime powers but whose term at
index 22 is 2^117. These are the Vsemirnov results in Cammarasana's manuscript
*Prime-Power-Free Fibonacci-Like Sequences via Covering Systems*.
-/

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

/-- The completed-square identity for every natural sequence index. -/
theorem completed_square_identity (n : Nat) :
    (2 * A (n+1) - A n)^2 =
      5 * (A n)^2 + 4 * C * (-1 : Int)^n := by
  sorry

/-- Modular exclusion for p = 2, index parity 0, and every natural exponent. -/
theorem no_square_2_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((2 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 2, index parity 1, and every natural exponent. -/
theorem no_square_2_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((2 : Int)^2)^k + (55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 3, index parity 1, and every natural exponent. -/
theorem no_square_3_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((3 : Int)^2)^k + (55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 5, index parity 0, and every natural exponent. -/
theorem no_square_5_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((5 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 7, index parity 1, and every natural exponent. -/
theorem no_square_7_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((7 : Int)^2)^k + (55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 11, index parity 0, and every natural exponent. -/
theorem no_square_11_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((11 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 17, index parity 0, and every natural exponent. -/
theorem no_square_17_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((17 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 19, index parity 0, and every natural exponent. -/
theorem no_square_19_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((19 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 23, index parity 1, and every natural exponent. -/
theorem no_square_23_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((23 : Int)^2)^k + (55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 31, index parity 0, and every natural exponent. -/
theorem no_square_31_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((31 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 41, index parity 0, and every natural exponent. -/
theorem no_square_41_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((41 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 47, index parity 1, and every natural exponent. -/
theorem no_square_47_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((47 : Int)^2)^k + (55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 61, index parity 0, and every natural exponent. -/
theorem no_square_61_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((61 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 107, index parity 0, and every natural exponent. -/
theorem no_square_107_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((107 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 181, index parity 0, and every natural exponent. -/
theorem no_square_181_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((181 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 541, index parity 0, and every natural exponent. -/
theorem no_square_541_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((541 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 1103, index parity 1, and every natural exponent. -/
theorem no_square_1103_odd (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((1103 : Int)^2)^k + (55194366361135497966436 : Int) := by
  sorry

/-- Modular exclusion for p = 2521, index parity 0, and every natural exponent. -/
theorem no_square_2521_even (k : Nat) (z : Int) :
    z^2 ≠ 5 * ((2521 : Int)^2)^k + (-55194366361135497966436 : Int) := by
  sorry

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

/-- Vsemirnov's original pair satisfies all seventeen covering conditions
    at every natural index. -/
theorem original_compatible : Compatible A0 A1 := by
  sorry

/-- Theorem 2 of Cammarasana's manuscript: for every natural index `n`,
    prime `p` and positive natural exponent `k`, the original Vsemirnov
    sequence term is different from the integer power `p^k`. -/
theorem prime_power_free (n p k : Nat) (hp : Nat.Prime p) (hk : 0 < k) :
    A n ≠ (p : Int)^k := by
  sorry

/-- Theorem 4 of Cammarasana's manuscript: there is a positive coprime
    pair of natural initial values, neither a prime power, compatible with
    the same seventeen covering conditions, whose term at index 22 is 2^117. -/
theorem covering_counterexample :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      (∀ p k : Nat, Nat.Prime p → 0 < k → (a : Int) ≠ (p : Int)^k) ∧
      (∀ p k : Nat, Nat.Prime p → 0 < k → (b : Int) ≠ (p : Int)^k) ∧
      Compatible (a : Int) (b : Int) ∧
      fibLike (a : Int) (b : Int) 22 = (2 : Int)^117 := by
  sorry

end Vsemirnov
