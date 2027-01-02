# Prime-power-freeness and a counterexample for Vsemirnov's covering system

This Lean 4 development targets Theorems 2 and 4 of Simone Cammarasana's
manuscript *Prime-Power-Free Fibonacci-Like Sequences via Covering Systems*.
It extends the author's archived formalization (Zenodo record 25725831)
and the earlier Palomar submission at commit
`b6fe00ea93d72638ef152230260d283e618ac7d2`.

## Mathematical statements

For the Fibonacci-like sequence with initial values A(0) = 106276436867
and A(1) = 35256392432, and recurrence A(n+2) = A(n+1) + A(n),
`Vsemirnov.prime_power_free` states that A(n) differs from p^k for every
natural n, every natural prime p, and every positive natural exponent k.
The sequence is defined over the integers. `Vsemirnov.original_compatible`
states that all seventeen covering triples (p,m,r) from Vsemirnov's
covering system satisfy p | A(n) for every n congruent to r modulo m.

`Vsemirnov.covering_counterexample` states that there exist positive
coprime natural initial values a and b, neither a positive power of a
prime, satisfying the same seventeen covering conditions, for which the
Fibonacci-like sequence with initial values a and b has term 2^117 at
index 22. The explicit witness is

* a = 7249620560807790314349634525271;
* b = 4900861205720310052063959292046.

Thus the Vsemirnov covering system admits both a prime-power-free sequence
and a compatible sequence containing a prime power. The manuscript's Nicol
results and its general conjecture lie outside the scope of this development.

## Proof approach

The completed-square identity uses the alternating quadratic invariant
C = A(1)^2 - A(0)A(1) - A(0)^2 = -13798591590283874491609.
The eighteen retained modular exclusions rule out integer squares of the
form 5*(p^2)^k + 4*C*s for the specified prime/parity pairs, where k is a
natural exponent and s is +1 for even indices or -1 for odd indices.
The file `certificate-witnesses.csv` documents the original modular witnesses.

For each covering triple (p,m,r), the proof establishes a period P of the
pair of consecutive terms modulo p, with m dividing P. Equality of the
modular states at indices 0 and P propagates by the recurrence. A finite
check over indices below P proves divisibility at every index congruent to
r modulo m. The file `covering-periods.csv` documents the periods used for
the two initial pairs. The 720 residue classes modulo the common covering
modulus each admit at least one covering prime with a certified obstruction
for the corresponding parity. This permits a direct use of the eighteen
exclusions. A covering prime dividing a power of a prime equals its base;
substitution into the completed-square identity yields the contradiction.

For the counterexample, compatibility uses the same periodic-state proof.
The initial values are coprime, and each has a simple prime factor
(29 for a and 2 for b) but differs from that prime itself. These facts
exclude positive prime powers among the initial values. Direct recurrence
computation establishes the value at index 22.

## Verification status

The previous 19-theorem version passed mechanical verification at the
commit cited above. The extended 22-theorem development compiles
successfully with the pinned Lean and Mathlib versions.
The finite arithmetic data have been independently checked in Python.
All 22 selected theorems have passed the local axiom audit and depend
exclusively on `propext`, `Classical.choice` and `Quot.sound`.
Independent Comparator verification of the extended version is pending.

To verify with the pinned Lean and Mathlib versions:

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Audit.lean
```

`Challenge.lean` contains the statements and shared definitions;
`Solution.lean` contains the corresponding proof scripts.
`comparator.json` selects the original nineteen declarations and three
sequence-level declarations. The CSV files are explanatory data, not
trusted proof inputs.

## Sources and attribution

* Simone Cammarasana, *Prime-Power-Free Fibonacci-Like Sequences via Covering
  Systems*, author-supplied manuscript, Theorems 2 and 4.
* Simone Cammarasana, *Prime-Power-Free Fibonacci-Like Sequences: Lean 4
  Formalizations of Nicol and Vsemirnov Constructions*,
  https://zenodo.org/records/25725831.
* M. Vsemirnov, *A New Fibonacci-like Sequence of Composite Numbers*,
  Journal of Integer Sequences 7 (2004), Article 04.3.7.

Author: Simone Cammarasana, CNR-IMATI. AI assistance is recorded in
`formalization.yaml`. The formalization is distributed under the MIT license.
