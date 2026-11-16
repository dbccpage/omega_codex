# LGGR checkpoint after the P3 import

Observed 2026-11-15. AuthorityEffect: None. [Machine-readable checkpoint](milestone_after_p3.json).
Omega main was verified at [cf7518990996](https://github.com/dbccpage/omega_codex/commit/cf7518990996e22d556997f8f269307085471e4f); LGGR publication custody remains pinned to `5a132051a6ca5f44eed0d3e72c964d524b04208f`.

## What is complete and what remains

| Scope | Completed scoped imports | Partial or assessment | Initial mapping only |
|---|---:|---:|---:|
| Volume I: 62 source records | 27 | 6 | 29 |
| Entire archive: 491 source records | 27 | 6 | 458 |

The other 18 papers contribute 429 records without dedicated claim-level followup. These are source-record counts, including definitions and overlapping/non-theorem claims. They are not counts of independent theorems or proof obligations. “Initial mapping only” does not mean there is no relevant proof in either repository.

The raw LGGR DAG has **662 nodes**: 148 PROVED_LEAN, 11 TESTED_RUST, 7 EMPIRICAL, 5 OPEN and 491 ARCHIVED_UNREPLAYED. Its archive status labels remain historical source-registration labels. The separate migration checkpoint carries current destination results without turning a comparison link into a local proof edge.

The completed scoped records are **B2, C1, C2, D2, D3, D4, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, P2, P3, M-THEOREM-1**. This includes the finite conditional C1 composition theorem and C2 definitions; it does not close the real exponential specialization.

## P3 and prerequisite integration

[Omega PR #185](https://github.com/dbccpage/omega_codex/pull/185) and its required prerequisites #174, #175, #177, #178, #179 and #183 are merged ancestors of the recorded main. P3's merge tree matches its reviewed head tree. The [P3 evidence](evidence/p3_reference_engine.json) binds the exact head, source custody, 21 reused Lean declarations in 13 registered modules, 139 API entries and classification of all 130 source tests.

Fresh execution on the merged tree passed **12 P3 tests, 8 P2 tests, 5 F2 helper tests and 247 graph regressions**, plus Rust workspace build, Fisher test compilation, DAG validation and Atlas validation. The 32 graph mutation cases ran individually to stay within memory limits. Logs and the checked input hashes are under [final_omega_main](evidence/final_omega_main/). The 438-job Lean build and S1–S4 checks were reused only after verifying that their relevant source/toolchain inputs were unchanged from the successful local integration run. This is not a claim that every Omega workspace test was rerun.

P3 reuses existing proofs and adds an implementation with declared Rust host adaptations. Its 4,680 actual Lean/Rust rows and original-source comparisons are bounded evidence, not an all-input compiler or Python-object equivalence theorem. Observed degeneracy warnings do not establish evaluator adequacy. Original destination receipts retain their pre-merge wording; this dated record establishes integration without rewriting them.

P2 reproduces the finite recorded synthetic inputs. All 37 notebook code cells match the pinned LGGR source, while five notebook narrative texts differ in Omega's canonical archive. Published PNG replay matches; PDF replay differences are retained. These facts do not establish complete publication byte equivalence.

## Partial and empirical work

- **F1**: Prospective empirical prediction and held-out measurement are unperformed; mathematics cannot substitute for the experiment.
- **F2**: Local calculus and the original floating helper are present on main. A literal real-valued host and compatible derivative/maximum interface remain unresolved. Additional scoped FTC proofs do not close this host bridge.
- **F3**: Conditional abstract single-crossing proofs and a source-bound numerical port are imported. Real-host and mean-value existence obligations remain open. Canonical F3 identity is DER-9132; historical DER-9127 now belongs to F2.
- **F4**: Finite normalized product and conditional Gibbs derivations are imported; the literal real exponential realization remains open.
- **F5**: The binary helper companion is derived. The published positioning statement remains a positioning statement, not a mathematical theorem.
- **P1**: Instrumentation assessment is imported; no empirical experiment was performed.

F3 is now **DER-9132**. DER-9127 is the F2 interval-domain node. The [identity mapping](https://github.com/dbccpage/omega_codex/blob/cf7518990996e22d556997f8f269307085471e4f/dag/derivations/09_information/f3_numeric_main_integration/identity_mapping.json) preserves the historical F3 paths and receipts.

## Records without dedicated closure

| Record | Initial disposition |
|---|---|
| B1 | DIRECT_REUSE |
| B3 | NON_THEOREM |
| B4 | MISSING_TARGET |
| D1 | DIRECT_REUSE |
| P4 | NON_THEOREM |
| P5 | COMPONENT_REUSE |
| P6 | NON_THEOREM |
| H1 | COMPONENT_REUSE |
| H2a | COMPONENT_REUSE |
| H2b | COMPONENT_REUSE |
| H2c | COMPONENT_REUSE |
| H3 | NON_THEOREM |
| H4 | NON_THEOREM |
| H5 | NON_THEOREM |
| H6 | NON_THEOREM |
| H7 | SOURCE_BUILD_REPLAY |
| I1 | COMPONENT_REUSE |
| I2 | CORE_REUSE |
| I3 | COMPONENT_REUSE |
| I4 | DIRECT_REUSE |
| I5 | DIRECT_REUSE |
| I6 | CORE_REUSE |
| I7a | COMPONENT_REUSE |
| I7b | COMPONENT_REUSE |
| OPEN-1 | MISSING_TARGET |
| OPEN-2 | MISSING_TARGET |
| OPEN-3 | EMPIRICAL_OPEN |
| OPEN-4 | EMPIRICAL_OPEN |
| S01 | MISSING_TARGET |

The full [correspondence matrix](claim_correspondence.json) retains each source statement, proof type, missing derivation and missing Rust check. Direct reuse candidates B1, D1, I4 and I5 are plausible next reviews; none is silently marked closed here.

## Compression decision

**No file is eligible for deletion.** All 941 LGGR archive files remain byte-identical to their source Git blobs. Of Volume I's 87 files, Omega's canonical archive has 80 identical files and seven different files, with none missing. The paper PDF and TeX remain identical. The differences are:

- docs/claim_code_map.yaml
- jupyter_notebooks/01_the_five_trace_phone_test.ipynb
- jupyter_notebooks/02_the_evaluator_defect_trichotomy.ipynb
- jupyter_notebooks/03_boundary_slices_and_composition.ipynb
- jupyter_notebooks/04_why_green_evaluators_can_lie.ipynb
- jupyter_notebooks/05_cancellation_and_poe_vs_moe.ipynb
- lean4/lggr_i_evaluated_path_kernels.lean

Reconcile the exact edition before transferring publication custody. The Volume I Lean leaves live inside that preserved publication package. The active local Rust oracle still has library, CLI, test and evidence consumers; it cannot be removed alone. The non-archive Lean modules also serve active lake/census/test consumers outside Volume I.

A future compression change must preserve the edition and all evidence, complete the destination derivations and checks, redirect consumers, and verify the complete remote import before deleting source material. This checkpoint starts no further derivation and removes nothing.
