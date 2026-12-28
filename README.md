
# Modular obstructions for the Vsemirnov Fibonacci-like sequence

This formalization extends the Vsemirnov project archived in Zenodo
(record 25725831, DOI: 10.5281/zenodo.25725831).

All 19 theorems compile successfully in Lean 4.37.1 and depend exclusively
on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
Independent Comparator verification is pending.

## Mathematical results

The initial values are 106276436867 and 35256392432, and the alternating
quadratic invariant has initial value C = -13798591590283874491609.

The formalization establishes the completed-square identity and eighteen
modular obstructions excluding integer squares of the form
5*(p^2)^k + 4*C*s, where k is any natural number, p is one of the specified
primes, and s is +1 for even sequence indices or -1 for odd sequence indices.

Each proof reduces the exponent modulo the original certificate period,
selects an auxiliary modulus and excludes all square residues in that
modulus. The CSV file documents one witness per exponent residue.

The formalized results cover the quadratic identity and modular obstructions.
The covering property, divisibility links and complete absence of prime
powers constitute further formalization objectives.

## Local verification

Run from the root of this project:

```sh
lake update
lake exe cache get
lake build Solution
lake env lean Audit.lean
```

The `Challenge.lean` file defines the theorem statements for independent
comparison. The `Solution.lean` file contains the corresponding complete
proofs.

The Comparator configuration is provided in `comparator.json`.

## Related research software

Zenodo: https://zenodo.org/records/25725831

CNR institutional research catalogue:
https://iris.cnr.it/handle/20.500.14243/611048

## Author

Simone Cammarasana

National Research Council of Italy (CNR)

Institute for Applied Mathematics and Information Technologies (IMATI)

## License

This formalization is distributed under the MIT license.