# Run

Date of this pass: 2026-11-17. Toolchain `leanprover/lean4:v4.33.0`. Rust checks use the paper package, not the main workspace.

## Lean

Command, from `lean4/`:

```powershell
lake build
```

The first build failed in `MarkWitnessFinite.lean` and stopped there.

- `exclusionDoesNotYieldIrrefl` applied `fin2ZeroNeOne` to a proof of `1 = 0`. The excluded pair is `(0, 1)`, so the contradictory equation is `1 = 0`. The fix is `h.2.symm`.
- `twoRolesOneOccupant` was written with an anonymous pair whose comma was parsed inside the function. The fix is `And.intro`.
- `fourPolesStayDistinct` used the side projection for `⟨0, 1⟩` against `⟨1, 1⟩`. Those sides are equal. The incidence projection is the one that differs.

The rebuild completed: `Built MarkWitnessFinite`, then `Build completed successfully (5 jobs)`.

Axiom dependencies were printed with `lake env lean` on a temporary file that imported both modules. That file was deleted after the print. It is not part of the paper.

| Declaration | Axioms |
| --- | --- |
| `orientedPairIrrefl` | `propext` |
| `orientedPairOnlyInstance` | `propext` |
| `identifyingEndpointsMakesALoop` | `propext` |
| `forgettingOrderIsNotOneBlob` | `propext` |
| `reciprocityPermitsALoop` | `propext` |
| `irreflRelatedMeansUnequal` | none |
| `exclusionDoesNotYieldIrrefl` | `propext` |
| `twoRolesOneOccupant` | none |
| `fourPolesStayDistinct` | `propext` |
| `localSidesDiffer` | `propext` |
| `distinctIncidencesDiffer` | none |
| `bridgesAndAllFourAreImpossible` | none |
| `dropP1Realizable` | none |
| `dropP2Realizable` | none |
| `dropP3Realizable` | none |
| `dropP4Realizable` | none |
| `reciprocalLoopCanFail` | none |
| `reciprocalLoopCanHold` | none |
| `reciprocalLoopNeedNotSeparate` | none |

No declaration depends on `Quot.sound`, `sorry`, or `Classical.choice`. `propext` is within the allowed set.

## Rust

Command, from the repository root:

```powershell
cargo test --offline --manifest-path dag/derivations/integration/mark_i_mark_ii_witness/code/Cargo.toml
```

Result: `finite_claims` ran 10 tests, 10 passed, 0 failed. The library unit tests and doc-tests were empty. No test was ignored.

The 10 tests cover P1–P13. P9 and P10 share the 64-assignment census. P11–P13 share the Boolean loop table.

## What was not run

The original files were not executed. There is no original program. The main `cargo test --workspace` and the root `lake build` were not run for this paper. The DAG validator was not re-run: this pass does not edit `dag/derivation_dag.json` or a pinned Lean file. Two links under `dag/derivations/` were pointed at `original/`. The receipt refresh rewrote 2 of 5222 rows in `dag/derivations/FILE_RECEIPTS.tsv` (the LF hash and the byte length of those two files). No other receipt row changed.
