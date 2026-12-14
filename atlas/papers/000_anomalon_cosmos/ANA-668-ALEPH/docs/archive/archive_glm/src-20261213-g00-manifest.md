# Archive manifest — GLM package, 2026-12-13

Naming convention: `src-20261213-gNN-kind-slug.ext`

`GNN` is the package order. The `G` keeps this sequence off `_ow/aleph/archive/` (`src-20261213-000` through `src-20261213-025`). Kinds: `wit` Lean witness, `syn` synthesis or table, `rct` build receipt, `pkg` package file.

The bytes of each source were renamed and were not edited. The working notes that use these names live one directory up: `glm_index.md`, `glm_developed.md`, `glm_prompts.md`.

These archived filenames are not Lake module paths. A replay that runs `lake build` copies the sources back to the original names in this table, into a scratch directory. It does not edit the archived bytes. This pass did not run `lake build`.

| New name | Original name | Contribution |
|---|---|---|
| `src-20261213-g01-wit-mark.lean` | `0.0.0.0.0.Mark.lean` | One-token presentation. `Presentation` is `Unit`. It does not identify that carrier with the empty carrier. |
| `src-20261213-g02-wit-relation.lean` | `0.0.0.0.1.Relation.lean` | One relational interface. `trivialOnMark` takes a supplied comparison and a supplied criterion. |
| `src-20261213-g03-wit-reports.lean` | `0.0.0.0.2.Reports.lean` | `Report` and `Demand` on an already supplied case. A demand does not assert that a report meets it. |
| `src-20261213-g04-wit-obstruction.lean` | `0.0.0.0.3.Obstruction.lean` | `O`: same report, different demand. A witnessed `O` rules out `Factors` for that report and demand. |
| `src-20261213-g05-wit-refinement.lean` | `0.0.0.0.4.Refinement.lean` | `Joint` pairs the reported value with the demanded answer. It assigns no cost. |
| `src-20261213-g06-wit-auth.lean` | `0.0.0.0.5.AuthIncompleteness.lean` | Restatement of the authorization-incompleteness source. Terms there are the hypotheses of each declaration. |
| `src-20261213-g07-wit-teaching.lean` | `0.0.0.0.6.TeachingInterface.lean` | Single-carrier teaching names. `O` still allows independent universes for report and need. |
| `src-20261213-g08-wit-report-capacity.lean` | `0.1.5.0.0.ReportCapacity.lean` | Finite report capacity, lawful lifts, and `EvolutionStep`. Coverage records two tactic edits. |
| `src-20261213-g09-wit-collision.lean` | `0.2.1.0.0.Collision.lean` | `Collision` is `O`, plus irreflexivity, symmetry, and survival under re-reading the report. |
| `src-20261213-g10-wit-cycle-period.lean` | `0.4.0.0.0.CyclePeriod.lean` | Three-edge cycle, `d0`, `period`, exactness, and a gluing receipt whose authority is `none`. |
| `src-20261213-g11-wit-additive-repair.lean` | `AdditiveRepair.lean` | `aggregate_replaceFirst`: one replacement changes the integer sum by the contribution difference. |
| `src-20261213-g12-wit-additive-repair-copy.lean` | `AdditiveRepair (1).lean` | Second copy of G11. The original filename contains a space and parentheses. |
| `src-20261213-g13-wit-aleph-root.lean` | `Aleph.lean` | Import root for the twelve vendored modules. It is not `fm/lean/Aleph.lean`. `DirectedSystem` is not imported. |
| `src-20261213-g14-wit-graded-factorization.lean` | `GradedFactorization.lean` | Depth-indexed factorization certificates. Coverage records a binder edit on `depthReport_depth_add`. |
| `src-20261213-g15-wit-synthesis.lean` | `AlephSynthesis.lean` | Descent boundary, kernel pattern, 3-cycle separator, anchor, round trips, bridges, and `free_or_paid`. |
| `src-20261213-g16-syn-synthesis.md` | `ALEPH_SYNTHESIS.md` | Investigator synthesis at revision `44c8016b6aeeeac6b95c7d5e09e56a1899dc4950`. AuthorityEffect: None. |
| `src-20261213-g17-syn-coverage.tsv` | `SOURCE_COVERAGE.tsv` | What was read at that revision, and what was left unread. |
| `src-20261213-g18-syn-crosswalk.tsv` | `THEOREM_CROSSWALK.tsv` | Declaration-to-owner table, including axiom footprints the investigator reported. |
| `src-20261213-g19-rct-build-receipt.txt` | `BUILD_RECEIPT.txt` | Source-reported clean `lake build` on Lean 4.33.0, exit 0, 78 axiom-free, 26 on standard axioms, `sorry` count 0. Not rerun. |
| `src-20261213-g20-pkg-lakefile.lean` | `lakefile.lean` | Two libraries, `Aleph` and `AlephSynthesis`. Its "byte-for-byte" sentence is the package comment. |
| `src-20261213-g21-pkg-toolchain` | `lean-toolchain` | `leanprover/lean4:v4.33.0`. The original file has no extension. |
| `src-20261213-g22-pkg-lake-manifest.json` | `lake-manifest.json` | Lake manifest: no packages, name `AlephSynthesis`. |

`src-20261213-g00-manifest.md` is this file. It was written for the archive. It is not a renamed source.

## Copies and lengths

G11 and G12 are the same 2094 bytes. SHA-256 `F19E88ACDE9324DCD814E049B58216E82A6B25E6D3E6C86C5ECD6E0A87CBDE5A`.

Local length against the `bytes_at_sha` column of `src-20261213-g17-syn-coverage.tsv`. This pass did not diff the files against revision `44c8016b`. The synthesis, G16 §0.1, is the investigator's account of the edits.

| Module | Coverage `bytes_at_sha` | Local length |
|---|---:|---:|
| `0.0.0.0.2.Reports` | 3188 | 3187 |
| `0.0.0.0.3.Obstruction` | 11865 | 11864 |
| `0.1.5.0.0.ReportCapacity` | 15029 | 15029 |
| `Woland/AdditiveRepair` | 2092 | 2094 |
| `Woland/GradedFactorization` | 859 | 885 |

All six files measured for line endings are LF-only and end in a newline: the mark, the reports, the obstruction, report capacity, graded factorization, and additive repair.
