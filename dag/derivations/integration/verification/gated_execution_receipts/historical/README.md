# Historical gated-execution receipts

Byte-for-byte copies of receipts whose path in `docs/gated_execution_receipts/` was taken over
by a successor receipt. The recorder writes `<stem>.json`, so a Rust suite with the same stem
as the Python suite it replaced overwrites the Python receipt; the copy here keeps that record.
Nothing in this directory is read by `gated_execution`, and no file here counts as a run of a
Rust check.

| File | Schema | Records | Bound commit | Successor |
| --- | --- | --- | --- | --- |
| `test_discrete_fisher_mutations.schema1.fb0c432.json` | `/1` (Python) | one gated run of `tests/test_discrete_fisher_mutations.py` (9 mutants, 5 tests, PASS), recorded 2026-11-12T23:29:35Z on Windows | `fb0c432da831320a6c386d06e57b680f43d18feb` | `../test_discrete_fisher_mutations.json`, schema `/2`, a run of `code/rust/checks/checks_g09/tests/test_discrete_fisher_mutations.rs` (15 mutants) |

The schema `/1` file is identical to the blob at `docs/gated_execution_receipts/test_discrete_fisher_mutations.json`
in commit `e0c54e773e8e77a30cefd5069fddc306049fc4f3` (git object `4be27685893bf8ce8b37d23f8e9eda689ad46233`).
