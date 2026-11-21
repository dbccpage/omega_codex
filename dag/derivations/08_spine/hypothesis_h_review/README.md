# Hypothesis H: Review, Repairs and Extension Proposals

Review date: 2026-11-19 (America/New_York). AuthorityEffect: None.

The campaign is present in the existing H worktree, with all 18 original
DER-150xx nodes connected to derivation notes, Lean modules, Rust kernels and
checks. This review repairs a certificate resource-bound defect and adds
[DER-15051](../der_15051_engine_certificate_boundary.md). It does not establish
Hypothesis H as a general mathematical or physical theory.

## Source and scope

The byte-preserved source is [Gemini's supplied inventory](gemini_inventory_original.md),
SHA-256 `5df868442a37241f2e14f383b5a2a89e7d244c297ed417def70c6a0db693724b`.
The reviewed checkout started clean at
`b381b3499cc818bb23add4ed9c2cee9e34e3a144` (`feat/nexus-wave2`).
GitHub metadata was rechecked: [#343](https://github.com/dbccpage/omega_codex/pull/343)
is merged at `51e0727aa6ba2f567b86759cb1257d520ba26cb8`, and
[#345](https://github.com/dbccpage/omega_codex/pull/345) is merged at
`3133ab2abc94473f341c7bdaed04e60379fb6135`, with head `b381b3499`.
[Anomalon #1715](https://github.com/dbccpage/anomalon/pull/1715) was open,
not merged, at `bf2add110785df7065f454e35776774e0c5346c9` when checked.
These are observations at review time, not permanent status guarantees.

The user's active root checkout is an older, extensively modified branch. The
review uses the existing H worktree and preserves the unrelated root changes.
The publication follow-up of 2026-11-20 includes disposable-output cleanup,
full Rust workspace verification, commits, a push and a pull request.
The Anomalon inventory is reviewed here as a source claim
and integration contract; its reported 544 Rust / 72 Python test results and
60-case benchmark were not independently re-executed here.

## Campaign correspondence

The complete machine-readable path inventory is
[`evidence/campaign_manifest.json`](evidence/campaign_manifest.json). Original module receipts
and historical execution records are retained.

| Original nodes | Lean module | Rust kernel under `code/rust/src/spine/information/` | Scope retained |
|---|---|---|---|
| DER-15009 | WitnessedDifference.FiniteCorrespondenceGate | finite_correspondence_gate.rs | Finite translations, shadow collisions, Regge-to-cut limits |
| DER-15000..15002 | WitnessedDifference.DiscreteSchrodingerRefinement | discrete_schrodinger_refinement.rs | Exact finite Cayley/action fixtures; cancellation needs its stated gap |
| DER-15010..15011 | WitnessedDifference.CayleyMengerSchlafli | cayley_menger_schlafli.rs | Rational algebra and the specified stellar Hessian; the angle bridge remains abstract |
| DER-15012 | WitnessedDifference.CurvatureRefinement | cayley_menger_schlafli.rs | Distinct intrinsic, cap and extrinsic refinement readouts |
| DER-15030..15033 | WitnessedDifference.LorentzSprinklingObstruction | lorentz_sprinkling_obstruction.rs | Rational finite-event obstruction and declared finite probability models |
| DER-15020..15022 | WitnessedDifference.ResidueRefinement | residue_refinement.rs | Fixed-table refinement, sampling/drift distinction and finite continuation tasks |
| DER-15040..15042 | BlackHoles.HappyThreeReadings | happy_three_readings.rs | Specified 20-qubit patch, 380 intervals and 410 minimizer pairs |
| DER-15050 | WitnessedDifference.EngineObstructionGate | engine_obstruction_gate.rs | Factor/MinResidue and parity contracts; Stage A supplied as an input |

This is a review of the supplied inventory, selected source contracts and
finite regressions. It is not a line-by-line audit of every campaign proof or
an independent scientific validation of all interpretations.

## Findings and repairs

**Certificate bound mismatch, repaired.** `decide_table` rejects more than 4,096
records, but `verify_factor_witness` and `verify_min_residue_witness` previously
accepted suitable oversized inputs. A factor for 4,097 equal records and a
lex-first collision at `(0,1)` in 4,097 records expose the discrepancy. The
independent verifiers now enforce the same resource policy before traversal,
including a cap on factor certificate rows. The new regression failed before
the repair and passes afterward. DER-15051 gives a separate Lean checker
contract, preserving the original proof source and receipts.

**Recorded metadata is not execution evidence.**
`verify_provenance_receipt(pinned_test4_provenance())` compares constants and
supplied counters. A copied valid record passes without reading the benchmark
or running the foreign code. The Rust API documentation now says exactly that.
The existing Rust test independently hashes the pinned DAG Git blob; that
specific check does not authenticate the other fields. Historical benchmark
claims remain attributed to their source until replayed against pinned bytes.

**Stage A and runtime activation need separate treatment.** The local Lean/Rust
adapter receives `Option<StageARefusal>`; it proves refusal precedence, not the
correctness of file confinement, receipt hashes, a TermsBook, or request binding.
Read-only inspection of clean Anomalon files at `bf2add1107` confirms this
activation boundary: screening activates when a descent request is supplied or
the require flag is set. Legacy callers omitting both retain compatibility
behavior. The Rust
[`evaluate_carrier_context_descent_gate`](https://github.com/dbccpage/anomalon/blob/bf2add110785df7065f454e35776774e0c5346c9/omega_engine/crates_rs/omega_woland/src/complete_bout.rs#L1347-L1370)
returns `Ok(None)` when the request is absent and the default-false flag is
unset; the Python
[`_apply_scene_descent_gate`](https://github.com/dbccpage/anomalon/blob/bf2add110785df7065f454e35776774e0c5346c9/omega_engine_woland/controllers/woland_bout_controller.py#L97-L122)
returns the receipt without screening on that route. Protected-output binding
applies when the host supplies protected records; otherwise the gate screens
the submitted table. The inventory's unconditional runtime wording is too
broad. No Anomalon code is changed or executed by this review.

**Catalog terms and theorem inputs differ.** `holds_on: [S0_lean_core_host]` and
an unchanged catalog do not mean that the application follows from the host
alone. The theorem signatures supply finite carriers, equality decisions,
translation maps, normalization laws, gap estimates, sampling laws, capacities
or recovery data as appropriate. The graph records the existing catalog term;
the derivations must continue to state the remaining inputs. No outside
observer or performed physical witnessing follows from a formal table model.

The current generated terms ledger reports 114 catalog rows, with 88 open and
26 retired, rather than the inventory's 93/21 split. The catalog and the four
named OWE records are unchanged from the review base; this repair adds one
S0-holder result, not a new term or retirement. The ledger classification and
the mathematical inputs of each theorem remain separate records.

**Specific claims need their existing limits.** The geometric Schlafli bridge
is an abstract rational cancellation interface: its own derivation records
missing root branches/normalizations and a fake geometric fixture. Sampling
sharpness is restricted to the stated two-fibre or single-fibre cases. The
HaPPY census concerns the declared patch. The engine derivation note's count
of "25 exported theorems" is corrected to 35, matching its source-bound receipt
and graph. These details supersede shorthand in the inventory.

OWE-120, OWE-10701, OWE-11000 and OWE-11004 remain open. Merging an application
PR would not by itself establish deployment, protected-source coverage on all
callers, or fulfil every operational obligation. Any later closure needs its
own checked statement and evidence.

## Verification

The seven original Rust suites passed 31 tests before the repair. DER-15051
adds nine Lean theorems, two input-capacity mutations, one duplicate-key
mutation, three malformed-certificate controls, and 341
actual Lean/Rust comparisons over every binary report/readout table of lengths
0..4. The comparison includes decision kind, lex-first collision indices,
positive/negative certificate acceptance and a smaller Lean capacity of 2.
The production 4,096-record limit is exercised by explicit Rust refusal tests.

See [`evidence/verification.json`](evidence/verification.json) for commands, actual outcomes and
source bindings. A normal workspace test run can skip environment-gated Lean
execution; only the explicit enabled runs establish that those tests executed.
The receipt generator reports every theorem's actual dependency set. No
passing finite test is promoted to a general Rust/Lean refinement proof.

At the initial review stage, the new gated suite was actually executed in the
uncommitted review worktree. It had no clean-commit gated execution receipt.
The graph audit then retained that evidence gap rather than marking DER-15051 perfected. The new
Lean receipt records checked source/import bindings and theorem dependencies;
it does not replace the separate execution receipt.

The full `lake build` passed all 762 jobs. All nine H module receipts were
verified (1,383 original theorems plus the nine new ones), all seven original
H mutation suites were replayed with Lean enabled, and the final finite Rust
suites passed 32 tests. The affected graph, ledger and integration regressions
also passed after their current count assertions were updated.

The initial full offline Rust workspace attempt was unqualified:
the final build stopped in the Windows linker with `LNK1318` (`LIMIT (12)` and
`FILE_SYSTEM (3)` PDB errors) while the drive reached zero free bytes. This is
not a passing workspace run. Only the partial linker output created for the
new review test was removed; existing repository and historical evidence files
were retained. The scoped tests above completed using the existing cache.

The subsequent full offline workspace rerun passed at the review base
`daa9cec2eb58801d859bf38ee8b737960dd1c066`: 5,266 passed, zero failed and 67
ignored across 755 test targets. Concurrency was limited to one build job and
two test threads. Separate required gates and enabled LGGR replays are recorded
in [`evidence/workspace_completion.json`](evidence/workspace_completion.json), with compressed
logs, exact source/artifact hashes and the disposable-output cleanup record.
The earlier disk-limited record remains unchanged. The archive relocation in
main PR #350 is a later integration step; this checkpoint does not certify that
different source tree.

The archive integration is pinned to `176ac73aaa1d14a0c18083ca6b1b29a96efa88a1`.
Its current custody records and byte-exact retained notebook variants are in
[`lggr_relocation`](../../../../operations/cicd/receipts/hypothesis_h_review/lggr_relocation/README.md).
The clean H execution receipt records three passed tests, zero skips and zero
failures against source commit `479fea01b95e5edde722f5d11f9255056ebd9a01`.
It includes the 341-table comparison and all three semantic mutations.
The failed registration replay remains separate historical evidence.

The regenerated audit records DER-15051 as `PERFECTED` under the repository's
audit policy, with a matching Git source binding. That policy label is scoped
to the stated certificate contracts and recorded checks. The H execution
receipt binds its Rust check, Lean module/receipt and imports; the broader Rust
kernel, DAG and workspace belong to the separate
[`evidence/publication_verification.json`](evidence/publication_verification.json) record.
The integrated verification results and preservation checks are recorded
there. Main continued changing in parallel; later commits are outside this
pinned verification snapshot. No OWE is closed and no term is retired.

The first integrated full workspace audit completed all 755 targets with
5,222 passed, 44 failed and 67 ignored. Its log and source hashes are retained.
The remaining repairs address exact graph counts, LF/CRLF atlas headings,
current custody bindings and the byte-exact earlier LGGR root variant removed
by the upstream consolidation. Original manifests and theorem receipts remain
unchanged. The final publication record distinguishes this failed audit from
the subsequent verification results.

The user then stopped further Lean execution and deferred Lean checks for the
upcoming refactoring. The unrestricted rerun is recorded as interrupted, with
no fabricated successful exit. Rust-only completion retains 198 completed test
targets and serially runs the remaining 540 Cargo-built test executables, with
140 Lean-related checks explicitly deferred and Lean unavailable on the child
PATH. Rust documentation tests also pass. The exact deferred list, commands,
executable digests and outcomes are retained in the publication evidence.
The earlier Lean build and clean H replay remain records of work completed
before this deferral.

## Proposed extensions, not implemented

| Priority | Proposed slice | Evidence that would count | Boundary to retain |
|---|---|---|---|
| 1 | Replay the foreign gate from pinned source, benchmark bytes and protected host records | Recomputed manifest hash; real CLI/host/controller execution; missing-request, omitted-flag, substituted-output and receipt mutation cases | No merge/deployment or OWE closure inferred from copied counters |
| 2 | Expand the certificate correspondence to raw serialized witnesses | Prove a parser/checker contract and compare duplicate keys, unseen rows, invalid indices, altered values, nonminimal pairs and exact-capacity inputs | Keep parsing, table semantics and provenance separate |
| 3 | Replace the abstract Schlafli angle interface with an inhabited geometric bridge | Construct a scalar host and nontrivial simplex satisfying root, branch, determinant and normalization laws; replay the fake-normalization counterexample | OWE-10701 stays open until the intended geometric result is supplied |
| 4 | Refine QM with explicit error transport between meshes | State maps, norm, time interval, comparison solution and bound; check the bound on exact rational examples and gap-loss countermodels | Norm preservation alone does not establish convergence or physical selection |
| 5 | Treat nonstationary reasoning as a declared changing-table task | Model record/readout drift, allowed channels and memory cost; check progress against adversarial new records | Fixed-population halving and sampling bounds do not transfer automatically |
| 6 | Extend HaPPY and Lorentz checks to new finite comparison classes | State new patch/rank/cut hypotheses or probability law; use independent enumeration and discriminating countermodels | Do not generalize one patch census or finite-grid law to arbitrary codes or continuum Lorentz symmetry |

Each proposed slice needs its own source pin, theorem inputs, graph edges,
Lean statement, executable witness/refusal checks and unresolved questions.
None is presented as already authorized foreign-repository implementation.

## Final main integration

The checked checkpoint is `2e314a187e30527e84399bb4e0fa50d261d88055`. Its evidence remains unchanged. The current integration reconciles main `30e1715c395061dca93b15ff8178bd6c267e8f79`; [integration_verification.json](../../../../operations/cicd/receipts/hypothesis_h_review/merge_current_main/integration_verification.json) records 21 targeted Rust checks, 127 end-to-end metadata checks, four ledger checks and Rust DAG validation. The merged graph has 3,646 nodes, 8,222 links, 693 registered Lean modules and 19,485 theorems. Main supplies the 115 catalog terms and its obligation changes; H adds no term or closure. Lean execution remains deferred.
