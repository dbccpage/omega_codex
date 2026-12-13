# Aleph campaign record

## Tfqm and WitnessedDifference absorption

Resumption point for the migration off `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.

- Branch target: `feat/aleph-absorb-tfqm-wdp`
- Source trees: `fm/lean/Tfqm` (40 Lean files), `fm/lean/AnomalonCosmos/WitnessedDifference` (202 Lean files), and `fm/lean/AnomalonCosmos/WdpReasoning` (4 Lean files)
- Owners: `fm/lean/Aleph/TfqmWdpDisposition.tsv`
- Init aggregate import: `Aleph.«1.9.0.0.0.AbsorbedInit»`
- External target: `Aleph.«1.9.0.0.1.AbsorbedExternal»`
- Mathlib companions remain outside the core Aleph import boundary: `AlephExternal` is at `fm/lean/Aleph/Math/AlephExternal`, and `Tfqm` is at `fm/lean/Math/Tfqm`. Core `Aleph` does not import them.
- `GEN-WDP-O01` through `GEN-WDP-O05` stay open. `SourceTaxonomy.md` stays absent.
- Imports use the Lake module name, the path relative to the owning library srcDir. Absorbed module docs follow the import block so Lean 4.33 accepts them.
- Lake builds an imported module when a library root uses the srcDir that owns the file. `AlephSrcMath` and `AlephSrcProofChecks` hold roots that no existing library owned. Those libraries are not `needs` of `Aleph` or `AlephAbsorbedInit`, because that edge cycles through the imported roots.
- `lake build AlephAbsorbedInit` completed 248 jobs on Lean 4.33.0 and exited 0. That build includes the four `WdpReasoning` modules at `Aleph.«1.1.3.0.0»` through `Aleph.«1.1.3.0.3»`. The two axiom-print modules add no theorems. `history_collision` depends on `Quot.sound`. The executable certificates depend on `propext` and `Quot.sound`.
- `lake build Aleph CosmosSpineChecks Research.QuantumFork AnomalonCosmos.U0.PointedOccurrence SuccessionDuration WirPrimitiveChecks` completed 460 jobs on Lean 4.33.0 and exited 0. Log `aleph_aggregate4_ca8ac3af.log` starts `2026-12-11T05:36:03.6564737-05:00` and ends `Build completed successfully (460 jobs).` then `EXIT:0`. `Geometry.CayleyMengerSchlafli`, `WitnessedDifference.CurvatureRefinement`, and `MetricInducedReggeHolonomy` import `Aleph.«1.1.0.0.28.FiniteHermitianization»`. The Math copy of that module stays. An earlier aggregate stopped because both copies declared `WitnessedDifference.FiniteHermitianization.Plane`.
- `Aleph.«1.9.0.0.1.AbsorbedExternal»` and `Aleph.«1.9.0.0.2.AbsorbedMathlib»` were not built on the core package. `AlephExternal` stays at `fm/lean/Aleph/Math/AlephExternal`; other Mathlib sources remain in `fm/lean/Math`. `SecondRun.Run` has no core Lake source directory, so `GenesisNoReturn` and `GenesisReplayRefinement` stay out of the init hub. `GenesisCarrierBridge`, `GenesisHottShadow`, `PromptGenesisImplementation`, `ProtectedAnswerTransport`, `GenesisProcessComparison`, and `GenesisDemandPolicy` stay out of the init hub.
- This commit removes `fm/lean/Tfqm`, `fm/lean/AnomalonCosmos/WitnessedDifference`, and `fm/lean/AnomalonCosmos/WdpReasoning`. `fm/lean/Aleph/TfqmWdpDisposition.tsv` is the owner map. `fm/lean/Math/Tfqm`, `fm/lean/Math/WitnessedDifference`, and `fm/lean/ProofChecks` stay.
- The branch was merged with `origin/main` `b7839a8ffa0ca4599d55d53a93bb6d1ea2220ce0`. Main had already moved some callers to other Aleph addresses. Those addresses stay. `OmegaCodex.Bridge` imports `Aleph.«1.1.0.0.34.GaussianIntQuantumReadout»`.
- `lake build Aleph CosmosSpineChecks Aleph.«0.3.5.0.5.SuccessionDuration» Aleph.«0.4.4.0.144.WirPrimitiveChecks»` completed 655 jobs on Lean 4.33.0 and exited 0. Log `aleph_merge_build4_ca8ac3af.log` ends `Build completed successfully (655 jobs).` then `EXIT:0`.


## Wave 2 naming migration

The implementation starts at `9e03f5c3cdef0d5191edcbe3ee17a4a6f7f5e20e`. Its Aleph and Anomalon trees have the same Git objects as the reviewed `62385639f9391f9ec8278657e7e530770efa6e07`.

The 43 original Aleph modules now have 41 source owners. Forty-one files moved to flat five-field addresses. The aggregate imports Relation directly in place of the empty Mark redirect. Mark now owns the two empty-report theorems in `Aleph.EmptyCarrier`. The old and new file paths, semantic namespace changes and original blobs are recorded in [the ledger](LEDGER.tsv). The arithmetic and Boolean-difference declarations from the old shared Ladder namespace are assigned by source.

The source census can be reproduced from the repository root.

```sh
git ls-tree -r 9e03f5c3cd fm/lean/AnomalonCosmos | awk '/\.lean$/ { n++; blobs[$3]=1 } END { print n, length(blobs) }'
```

The result is **699 paths and 698 distinct Lean blobs**. The five Babel sources are included. The historical Wave 1 table below records the 405 paths counted in that checkout. The original `aleph_001.lean` ledger row is partial because the existing restatements cover selected theorems.

Lean 4.33.0 (compiler commit `d8b18978322de05a8f3dba51ef03cf5461676c17`) compiled the first quoted dotted import in a fresh package. From a clean worktree, `lake build Aleph` in `fm/lean` completed 44 jobs. `lake lean nf/NormalFormsCore.lean` succeeded and reported no axioms for its four printed theorems. The normal-forms consumer continues to use the public Obstruction and Refinement declarations.

Draft review for the naming migration is [PR #1190](https://github.com/dbccpage/omega_codex/pull/1190).

### Compiled declaration comparison

The independent baseline-to-`f4509b8634` comparison matched all 1,757 compiled declarations. It covers 562 theorem constants (including generated theorems), 79 registered instances, 66 constructors, 48 inductives, 48 recursors and 25 private declarations. The theorem types, axiom dependencies, and instance priorities and ordering match under the file-scoped name map. Ten derived `Repr` definitions display 22 renamed constructor labels. The [compiled crosswalk](DeclarationOwners.tsv) records the old and new source, declaration, kind, axioms and changed display strings at this migration checkpoint.

### Comparison laws and executed receipts

Report and need types can inhabit independent universes. `Aleph.Obstruction.RelWitness` takes one relation for reports and one for needs. Reflexivity of the need relation rules out a diagonal witness. Symmetry of both relations supplies symmetry. A relation-preserving decoder which recovers every need conflicts with a witness. Equality for both relations specializes definitionally to `O`.

The three analytic host records now specialize the single role-indexed `Aleph.TwoPointIndexObstruction.IndexedHost`. The constructor, projections and recursor take the former host’s role. The two-point obstruction holds for every role on its supplied Nat indexing.

The class ledger uses deduplicated need labels for its sharper bound. The existing finite-practice computation recovers the five corresponding fields of all three historic practice receipts. In the one-feature pool stream, execution finds three refusals, **two distinct retained residual pairs**, one resolved mistake, and four remaining ordered collisions. The literal historical tuple has a different residual count. The global verdict on the supplied three-edge integer cycle is true exactly when the cochain is exact.

## Native semantic migration

The new owners operate on finite reports, ordered histories, four-constructor extension syntax and integer cochains. This migration starts from the [comparison and receipt review](https://github.com/dbccpage/omega_codex/pull/1193). At its first native integration checkpoint, 47 of the 699 original Anomalon sources have been retired and 652 remain. The 47 comprise 20 semantic merges, seven moves, three duplicate sources and 17 wrappers. The ledger records the source blob, current owner and next obligation for each baseline file. Pending rows have an inventory entry and still require semantic review.

| Family | Checked result | Scope and control |
| --- | --- | --- |
| Relations | 587 distinct compiler declarations, including private/generated names, resolve at the new owners. Lean compared all 550 expressions with bodies, the types of all 587, axiom sets and instance priorities. | The shared Beginning blob appeared at two paths. Eight substantive old files had 2,360 lines and their 24-file transitive source closure had 7,104. The revised owners have 2,365 lines and the 29-file closure has 8,002, including the added laws and controls. [Contract translations](../verification/aleph_relation_contracts.tsv) |
| Original minimum | An actual two-item L extension and an anchored F extension attain the item minimum of 2 and lexicographic minimum of (2, 1) over the full language, including newRuleAll. | Infinitely many arities tie at item cost two. RT-09 retains the re-collapse of an unrequested distinction after a valid repair. RT-01 retains the zero price of extra unary terms under arity-only cost. [Original grammar interpretation](0.1.3.1.0.GrammarMinimum.lean) |
| Report and practice | On a fixed ordered enumeration the first-occurrence word has exactly the original equality kernel, is invariant under equal kernels and is idempotent under re-embedding. The five-question learner stream retains two distinct residuals and four active ordered collisions. | An independent implementation replayed 9,331 inputs, including 8,832 inconsistent tables. The old four-residual pool total is recovered only after appending the full pair census. [Finite report normal form](0.2.2.0.1.FiniteReportNormalForm.lean) · [Practice receipts](0.3.3.1.1.PracticeReceipts.lean) |
| Passage and diagnostics | An accepted indexed operation derives a real target, preserves the specified observations, and discharges its designated pair. Among nine previous classifier files, 425 of 438 elaborated types carry across the name map and 13 have explicit original-domain instantiations. | The initial reachable obstruction is directed. A forged diagonal obstruction is possible in a raw state. An operation can discharge one registered pair while another remains active. [Classifier crosswalk](../verification/repair-contracts.json) |
| Restricted cochains | The two-vertex integer coboundary embeds into the three-edge cycle with vertices 0 and 2 identified. The dual certificate gives a lower bound and two attaining root-fixed gauges leave different residuals. | Multiplying integers by the same positive factor is injective. The stored objective pair alone certifies its gap. The constructive comparison with every competing gauge uses the actual finite minimization certificate. [Integer objectives](0.4.1.0.1.ObjectiveGap.lean) |
| Bounded syntax | The evaluator returns a reachable halted word for the supplied machine and budget. Finite evidence for the eight Kleene constructors validates a particular input/output pair. | A timeout leaves existence of a later result open. The six separate finite controller/strategy theorems keep their source profile. [Bounded evaluator](0.8.4.0.0.BoundedMachineEvaluation.lean) · [Kleene certificates](0.8.4.0.1.KleeneEvaluationCertificates.lean) |

The three old indexed host types and their 60 generated declarations specialize the role-indexed host. The independent reduction checks covered every projection and its recursor on a constructor at arbitrary role. Historical receipt keys denote the original edition. Live verification re-elaborates the current owner and checks registered theorem names, exact source paths, imports and transitive digests. Lean 4.33.0 checks the main package. The separately configured Init-only Math clients have also been compiled with their native Lean 4.34.1.

From `fm/lean` the reproducible native checks include the following commands.

```sh
lake build Aleph +CosmosSpineChecks
lake lean nf/NormalFormsCore.lean
lake lean ProofChecks/Reasoning/GradeOne/CochainArithmetic.lean
lake lean Derivations/Reasoning/GradeOne/ConstructiveBounds.lean
lake env lean verification/RepairContracts.lean | python3 verification/check_repair_contracts.py
lake env lean --run verification/ExportPassageCases.lean | python3 verification/check_passage_replays.py
```

## Cosmos experiments

The five Babel sources have 1,385 named source declarations and 5,264 compiled constants. All five are retired. The full crosswalk covers arithmetic, quotient and localization universal properties, reconstruction and finite readouts. Across the campaign 52 original Anomalon paths are retired and 647 remain. [Babel contracts](../verification/aleph_babel_contracts.tsv) The on-disk folder `fm/lean/AnomalonCosmos/TheLibraryOfBabel/` contained only the `cosmos_dag` census and has been removed. The live module graph is [aleph_dag.json](Education/aleph_dag.json).

| Experiment | Result under the stated terms |
| --- | --- |
| Feature acquisition | The policy sees reported residual pairs, offered features, prices and budget. On 48 held-out tasks the witnessed policy matched exhaustive minimum plans and ties, evaluating 128 subsets against 1,820. Greedy evaluated 387, missed a feasible budget and paid above minimum on two repairs. |
| Minimum cost | At the original two-item/arities-at-most-two bounds the preserved executable gives three L classes and five F classes. The unrestricted proofs apply to the declared grammar. An explicit acquisition schedule costs four with local minima and three with a globally optimal shared instrument. |
| Finite report encoding and task-bound replay | On 48 held-out tables, canonical equality frames used 5,436 bytes and literal frames 13,563. For exact values the selected frames used 9,439 bytes, with losses on some inputs. Proof and replay evidence adds its own cost. The independent checkers agreed on 3,396 typed trace cases and 467 remaining pairs across 107 policy prefixes. |
| Dynamics | A weak simulation can write its state into an unobserved budget. The native observation is constant on the relevant cycle. An admitted reversible visible bit produces a faithful toggle with explicit old-state projection. |
| Finite quantum and topology | For two rational preparations the Z report is (½, ½) while X yields 1 or 0. Both dephased preparations yield ½ on X. A classical two-box model shares the coarse-report obstruction. The torus needs exactly two charged binary readings to distinguish its four closed classes. All 256 edge records were replayed. |
| Geometry and transport | Equal Regge zone totals preserve every zone variation while local deficit lists can differ. Three reported integer translations admit compatible origins exactly when their cycle fixes every reading. Tagged presentation transport preserves witnessed paths, including its automorphisms. |

The common obstruction theorem explains failed decoding in these examples. The operations, measurement prices, rational matrices and evolution laws are supplied. Held-out subset counts and exact finite costs answer the stated tasks. They give no general search-speed or physical-selection theorem.

Run the physics, geometry and clock examples from `fm/lean` with `lake env lean --run verification/RunCosmosExperiments.lean | python3 verification/check_cosmos_experiments.py`. The grouped build is `lake build Aleph`. From the repository root, `python3 fm/code/replay_aleph_genesis_minima.py` reconstructs the original bounded minimum certificates. The exact wire protocol and mutation entry points are in [task-bound replay](../verification/task-bound-replay.md).

## Historical Wave 1 handoff

The following records the published Wave 1 slice and its implementation session.

- Pull request: `https://github.com/dbccpage/omega_codex/pull/1183`
- Branch: `feat/aleph-mark-relation-core`
- Reviewed head: `9ba2ebd8b522d5466fcc09bb9c82ea300d4fa047`
- Base at publication: `e4e3d51ed680e343b4f91b7c6b6764c996252454`
- Do not resume on `chore/anomalon-moscow-woland-cleanup`. That checkout is a separate dirty tree and is not this pull request.
- Do not merge pull request 1183 from this record. Do not merge pull request 1177 onto this aggregate.
- `Aleph.ANA000.«001.Mark»` imports `Aleph.«000_010_Relation»`. A file that imports only the historical module obtains `Aleph.Mark.Presentation` and `Aleph.Relation.Irrefl` through that import.
- The next mathematical slice is still Wave 2. It is not started.

## Publication check

Checked on 2026-12-10 from `fm/lean`. `Get-Process -Name lake,lean` showed no such process before the commands. Toolchain file `fm/lean/lean-toolchain` is `leanprover/lean4:v4.33.0`.

The Lean inputs were the files in reviewed head `9ba2ebd8b522d5466fcc09bb9c82ea300d4fa047`, except `fm/lean/Aleph/ANA000/001.Mark.lean`. Every other path under `fm/lean/Aleph`, plus `fm/lean/Aleph.lean` and `fm/lean/nf/NormalFormsCore.lean`, had the same blob as that commit. This record is not a Lean input. A temporary file `Aleph/ANA000/RedirectCheck.lean` imported only `Aleph.ANA000.«001.Mark»` and was deleted after the check. It is not a library module.

| Command | Exit |
| --- | --- |
| `lake lean Aleph/ANA000/RedirectCheck.lean` | 0. Printed `Aleph.Mark.Presentation : Type` and `Aleph.Relation.Irrefl {α : Type} (r : Aleph.Relation.On α) : Prop` |
| `lake build Aleph` | 0. `Build completed successfully (46 jobs).` |
| `lake lean nf/NormalFormsCore.lean` | 0. `extremum2Cochain_is_joint`, `scalar_max_fails_quotient_descent_witness_is_O`, `two_deletion_obstruction`, and `two_deletion_misses_one_deletion_pair` depend on no axioms |

The receipts in Implementation session were runs on the dirty checkout at `9ddf0faee4`. They are not this publication check.

## Implementation session

This section records the session that wrote the working tree before pull request 1183. It is not the current handoff.

- HEAD: `9ddf0faee4b6912ac0de875d6d5d2aaff33aced5`
- Branch: `chore/anomalon-moscow-woland-cleanup` (not switched)
- Integration revision for this pass: the working tree, not a new commit
- `fm/lean/Aleph/` and `fm/lean/Aleph.lean` are untracked relative to HEAD
- `fm/lean/nf/NormalFormsCore.lean` was already modified. The review pass set its header to the owning Lean 4.33.0 toolchain and added `two_deletion_misses_one_deletion_pair`
- No stage, commit, push, merge, or PR edit. PR 1177 was queried and was not updated
- Accepted commits this pass: none

## Profiles

| Profile | Toolchain file | Compiler | This pass |
| --- | --- | --- | --- |
| `fm/lean` Aleph | `fm/lean/lean-toolchain` | Lean 4.33.0 | Built. Init only. No Mathlib import in the active core |
| `fm/lean/Math` | `fm/lean/Math/lean-toolchain` | Lean 4.34.1 | Not built |
| `fm/lean/Math/MUB` | `fm/lean/Math/MUB/lean-toolchain` | Lean 4.36.0 | Not built |

No `lean-toolchain` at depth 3 named a Lean 4.35.0 package. A 4.35.0 route was not established. `NormalFormsCore.lean` names the owning toolchain in `fm/lean/lean-toolchain`, Lean 4.33.0.

Aleph package: `fm/lean/lakefile.toml`, library `Aleph`, `srcDir = "."`, `roots = ["Aleph"]`. `Aleph` is not in `defaultTargets`. Build route: from `fm/lean`, `lake build Aleph`. A guillemet module name is not a PowerShell lake target; the aggregate target is `Aleph`, which imports `Aleph.«000_030_Obstruction»`.

Evidence for the aggregate, from `fm/lean`, after `Get-Process -Name lake,lean` showed no such process: `lake build Aleph` exit code 0. `Build completed successfully (46 jobs).` An earlier attempt in the review pass exited 1: `ANA006/Mind.lean` unfolded only `Collision`, so `rw` did not see the report inside `O`. The successful rebuild unfolds `Collision` and `Aleph.Obstruction.O` at those two sites. New core theorems in that rebuild print as depending on no axioms, including `markComparison_const`, `mark_source_no_obstruction`, `cert_blocks`, `empty_source_no_pair`, and `occasion_obstruction`. A later `lake build Aleph` from `fm/lean`, after the same process check, also exited 0 with `Build completed successfully (46 jobs).` That run elaborated `empty_source_no_factors`, which prints as depending on no axioms. `000_030_Obstruction` imports `Aleph.ANA001.«006.EmptyReport»`. That file has no imports, so the import does not cycle. `Aleph.Issue1.pregen_carrier` depends on `[propext, Quot.sound]`. `pregen_blocks_onL2_notISP_hilbertSpaceForm` depends on no axioms. Pre-existing modules still print `propext`, `Quot.sound`, and, for `Aleph.ANA006.DemandVacuum.vacuum_superluminal_no_proper_time`, `Classical.choice`.

That aggregate build is not evidence for `nf/NormalFormsCore.lean`. The file is not an Aleph root.

Evidence for that file, from `fm/lean`, after the same process check and after the aggregate rebuild: `lake lean nf/NormalFormsCore.lean`. Revision: working tree on HEAD `9ddf0faee4b6912ac0de875d6d5d2aaff33aced5`, not a new commit. Exit code 0. Printed that these four depend on no axioms: `NormalForms.extremum2Cochain_is_joint`, `NormalForms.scalar_max_fails_quotient_descent_witness_is_O`, `NormalForms.two_deletion_obstruction`, `NormalForms.two_deletion_misses_one_deletion_pair`.

## Cohort

Counts are `*.lean` files on this working tree. A file count is not an elaborated-proof census. `fm/lean/SourceTaxonomy.md` and `fm/lean/SourceTaxonomy.tsv` are absent and stay absent.

| Root | Lean files | Role recorded here |
| --- | --- | --- |
| `fm/lean/Aleph` | 43 | Active core plus later-wave modules still on ANA paths |
| `fm/lean/AnomalonCosmos` | 405 | Separate source tree. Not absorbed in this pass |
| `fm/lean/Math` | 200828 | Separate package and compiler. Not a current theorem audit |
| `fm/lean/Tfqm` | 40 | Not edited |
| `fm/lean/Sciences/Physics` | 166 | Quantum 150, Relativity 16. Not edited |
| `fm/lean/ProofChecks/Tfqm` | 572 | 22 root files, Contract/Challenge 268, Contract/Solution 268, Contract/Group 14 |

The earlier 189504 Math figure and the earlier 699-file AnomalonCosmos figure are not these counts.

The Aleph aggregate builds the modules imported by `fm/lean/Aleph.lean`: the five `000_` modules, `ANA000/000.PreGen`, `ANA000/001.Mark`, `Issue1/Carrier`, the ANA001 ladder and early modules, ANA002, ANA004 Collision and Decoder, ANA005 Gluing, ANA006, ANA007 Kernel, and `AxiomReport`. `Aleph.lean` imports the redirect `ANA000/001.Mark`. `ANA001/000.TwoRules` does not. `nf/NormalFormsCore.lean` is not an Aleph root. Its elaboration receipt is the `lake lean` command above.

## API

Reading addresses `000_000` through `000_040` are not parents, not values of S(n), and not dimensions.

| Module | Namespace | Carrier or main declaration |
| --- | --- | --- |
| `Aleph.«000_000_Mark»` | `Aleph.Mark`, `Aleph.EmptyCarrier` | `Presentation` is `Unit`; empty carrier `Presentation` is `Empty` |
| `Aleph.«000_010_Relation»` | `Aleph.Relation` | `ofComparison`, `trivialOnMark`, `Irrefl`, `Witnessed` |
| `Aleph.«000_020_Reports»` | `Aleph.Report` | `Report`, `Demand`, occasion `pi` |
| `Aleph.«000_030_Obstruction»` | `Aleph.Obstruction` | `O`, `Factors`, `Cert` |
| `Aleph.«000_040_Refinement»` | `Aleph.Refinement` | `Joint` |

`002.Bare.lean` is deleted. It is not an import. The historical module `ANA000/001.Mark.lean` does not define `Aleph.Mark` or `Aleph.Relation` itself. It imports `Aleph.«000_010_Relation»`, which imports `Aleph.«000_000_Mark»`, and those modules define `Aleph.Mark.Presentation`, `Aleph.EmptyCarrier.Presentation`, and `Aleph.Relation.Irrefl`.

`Aleph.Collision`, `Aleph.ANA002.DemandCover.Collision`, `Aleph.ANA006.Mind.Collision`, and `Aleph.ANA007.Kernel.Collision` are abbreviations of `Aleph.Obstruction.O`. They are not a second defining equation.

### Declaration crosswalk

| Former | Current |
| --- | --- |
| `Aleph.Mark` as `Empty` in `001.Mark` | `Aleph.EmptyCarrier.Presentation` |
| `Aleph.ANA000.«002.Bare».Mark` | `Aleph.Mark.Presentation` |
| `Aleph.Relation` on `Unit` | `Aleph.Relation.trivialOnMark` |
| `Aleph.Irrefl`, `Aleph.Symm`, `Aleph.irrefl_witness_ne` | `Aleph.Relation.Irrefl`, `Symm`, `irrefl_witness_ne` |
| `Aleph.mark_nothing_required`, `Aleph.mark_no_witness` | `Aleph.EmptyCarrier.nothing_required`, `no_witness` |
| `Aleph.mark_every_relation_irrefl`, `Aleph.mark_every_relation_symm` | `Aleph.Relation.empty_irrefl`, `empty_symm` |
| `Aleph.constant_question_decodes` | `Aleph.Report.constant_demand_decodes` |
| Bare `Admission`, `Report`, `Demand` | `Aleph.Report.Admission`, `Report`, `Demand` |
| Bare `Relation`, `C`, `S` | `Aleph.Relation.ofComparison`, `markComparison`, `markCriterion` |
| Bare `O`, `Factors` | `Aleph.Obstruction.O`, `Factors` |
| Bare `obstruction_blocks_factor` | `Aleph.Obstruction.O_blocks_factors` |
| Bare `subsingleton_source_no_obstruction` | `Aleph.Obstruction.subsingleton_source_no_obstruction` |
| Bare `unit_no_obstruction` | dropped. Mark refusal is `Aleph.Obstruction.mark_source_no_obstruction` |
| Bare `Joint` and `joint_adequate`, `joint_eq_iff`, `joint_least`, `adequate_preserves` | `Aleph.Refinement` with the same statement shapes |
| Bare `pi`, `N`, `Nsame` | `Aleph.Report.pi`, `keepCase`, `Aleph.Refinement.sameToken` |
| `mark_has_no_rung`, `mark_no_separated_pair`, `mark_no_ratio_pair` | `empty_carrier_has_no_rung`, `empty_carrier_no_separated_pair`, `empty_carrier_no_ratio_pair` |

Added in this pass, not renames: `presentation_not_empty_carrier`, `markComparison_const`, `Witnessed`, `Cert`, `ExistsPair`, `cert_to_witnessed`, `directed_not_obstruction_relation`, `mark_source_no_obstruction`, `empty_source_no_pair`. `directedWitness` is not in the module. `empty_source_no_factors` is `¬ Factors emptyReport emptyAnswer`. Its proof applies `Aleph.ANA001.EmptyReport.no_report_in_empty_expr` to the decoder `Factors` would require. The refusal is the missing function `Unit → Empty`, not a recovery equation at a source element. `empty_source_no_pair` stays the separate no-witness fact.

`two_deletion_misses_one_deletion_pair` is a check of the existing `twoDeletionDemand` on `[10, 9]` and `[10, 2]`. `two_deletion_obstruction` is the different pair `[10, 9, 8]` and `[10, 9, 2]`.

## Open pull request 1177

Queried. Not updated, not pushed, and not merged.

- Number: 1177
- URL: `https://github.com/dbccpage/omega_codex/pull/1177`
- State: open
- Title: `feat(aleph): record the first Issue1 step from PreGen`
- Base: `main`
- Head branch: `feat/aleph-issue1-pregen-carrier`
- Head SHA: `37cc95833d85b85ab695df37d1787661fa8b2614`
- Its `fm/lean/Aleph.lean` imports `Aleph.ANA000.«002.Bare»`, after `001.Mark`, `000.PreGen`, and `Issue1.Carrier`
- Its `Issue1/Carrier.lean` states `pregen_does_not_supply_ell2_carrier`. Inner product, completeness, a bounded operator, ell-two, and a closed subspace enter as parameters. That text says `OnL2` is not stated there
- The working-tree `Issue1/Carrier.lean` is the Nat-index text: `NatIndexed`, `ends_not_nat_indexed`, `OnL2Host`, `NotISPHost`, `HilbertSpaceFormHost`, and `pregen_blocks_onL2_notISP_hilbertSpaceForm`. This pass did not edit that file
- The local Bare removal does not reconcile that branch. The branch must not be merged onto the rewritten aggregate until the Bare import is gone

## Tasks

| ID | Status | Owner | Reviewer | Prerequisite | Result |
| --- | --- | --- | --- | --- | --- |
| W0-intake | integrated as this record | this pass | recorded with W1 | working tree | cohort, profiles, build route, PR 1177 |
| W1-core | built, review items fixed, uncommitted | this pass | review items 1–15 fixed in tree | W0 route | five modules, Bare removed, Collision abbreviations, both receipts above |
| W2 through W12 | queued | unset | unset | W1 review recorded | not started |

## Open items

- Waves 2–12 were not started
- Math, Tfqm, Physics, and ProofChecks were not built
- ANA001 and later folders stay on their current paths
- `Issue1/Carrier.lean` is unchanged. Its OnL2 statement is not a claim about that condition outside the recorded host
- `ANA005/Gluing.lean` `localGreen` was not edited
- PR 1177 stays open with its Bare import

## Session resume, historical

Superseded by the Wave 2 handoff. Kept as the instruction written during the implementation session.

Stay on `chore/anomalon-moscow-woland-cleanup`. This pass recorded the Wave 1 review and did not start Wave 2. The next mathematical slice is Wave 2: presentations, S(n), MSS, and an attained extension minimum with its comparison class and cost. The declared carrier table is not a derived tower.

Still queued, and not Wave 1 code: finite partition forms, the mixing-repair example, and the torus loop-parity readout. Do not recreate `SourceTaxonomy.md` or `SourceTaxonomy.tsv`. Do not restore `002.Bare.lean`. Do not merge PR 1177 onto this aggregate while it imports Bare. Rebuild with `lake build Aleph` from `fm/lean` only when the sources changed and no `lake` or `lean` process is running.
