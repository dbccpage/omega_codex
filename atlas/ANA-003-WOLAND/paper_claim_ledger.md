# ANA-003-WOLAND Claim Ledger

- **Level ID:** `ANA-003` (integrated from `ANA-998-WOLAND-RETINUE`; historical claim IDs `ANA998-*` preserved)
- **Status:** The rows below explain checks. They are not a committed-source `W-RUN` certificate. Later waves stay closed.
- **AuthorityEffect:** None.
- **Owner:** [`fm/lean/OmegaEngine/Moscow/Woland/RetinueRun.lean`](../../fm/lean/OmegaEngine/Moscow/Woland/RetinueRun.lean)
- **Python control:** [`code/check_retinue_run.py`](code/check_retinue_run.py)

Note from original `ANA-998` ledger: the active crosswalk rows were referenced at `../canonical_aleph_claim_crosswalk.tsv` (historical path, absent at current tree); the unified spine ledger stops at `ANA-004`, and these claims are not rows in that spine.

| Claim ID | Claim | Lean declaration | Shipped function | Status |
| --- | --- | --- | --- | --- |
| `ANA998-ARCHIVE` | Archive admission is exact equality with `FULL` and `l4`. `FULL ` and `l4 ` are refused. | `OmegaEngine.Moscow.Woland.exact_full_l4`, `trailing_completeness_refused`, `trailing_stop_refused` | `archive_gate_admitted` | `CHECKED` |
| `ANA998-FAMILY` | The recorded free-model list has a family other than `meta`. A pool of `meta/` ids has none. | `recorded_models_differ_in_family`, `same_family_pool_refuses` | `pick_different_family` | `CHECKED` |
| `ANA998-LIVE` | Mode `live` is not authorized. Mode `offline` is. | `live_mode_refused`, `offline_mode_authorized` | `live_mode_authorized` | `CHECKED` |
| `ANA998-FUGU` | A missing base yields `fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env`. A non-empty fallback is a failure and is not requested. | `missing_fugu_base_names_the_variable`, `nonempty_fallback_rejected` | `run_offline` | `CHECKED` |
| `ANA998-HELD` | The two held-out Woland notes are not members of `wave0Paths`. | `held_002_not_in_wave0`, `held_003_not_in_wave0` | `wave0_feeds_extraction` | `CHECKED` |
| `ANA998-EMPTY` | `W-RUN` allows no archive path. | `wRun_allows_no_archive` | ledger cell `none` | `CHECKED` |
| `ANA998-KERNELS` | The four repair kernels are imported and were not run by `W-RUN`. | `AdditiveRepair`, `ProjectionCertificate`, `DirectedSystem`, `GradedFactorization` | none in this wave | `ON_DISK` |
| `ANA998-LATER` | Waves after `W-RUN` are not marked passed by this paper. | none | none | `CLOSED` |
| `ANA998-LOCAL` | The Rust receipt with `w_run_certificate` false is a reported execution, not a committed-source W-RUN certificate. | none | `w-run-closure.json` | `NOT_A_CERTIFICATE` |

`CHECKED` means the Lean declaration reduces and `check_retinue_run.py` calls the shipped function. It does not mean a later wave ran.

## RN-011..RN-022 rows (2026-12-25)

Checker column names Rust tests in `src/omega_engine_v0` (crate
`_v0`) or `src/omega_engine_v0_runtime`, run on the PR tree.
`CHECKED` here means a finite construction was exhaustively
checked by the named test; it does not mean a Lean declaration
exists.

| Claim ID | Claim | Checker / test | Status |
| --- | --- | --- | --- |
| `ANA998-RN011` | On Bool x Bool, an obstruction certificate for the second-bit demand admits exactly four minimal repairs, two incomparable; detection does not determine a repair. | `domain::witness::tests::rn011_obstruction_certificate_does_not_determine_a_repair` | `CHECKED` |
| `ANA998-RN012` | The first-bit representation of Bool x Bool is internally reduced and externally inadequate for the second-bit demand. | `domain::witness::tests::rn012_internally_reduced_but_externally_inadequate` | `CHECKED` |
| `ANA998-RN013` | Forget, Refine (by retained data only) and Lift are distinct operations; after a forget, no refinement by retained data re-separates a merged pair (all 9 keys on the retained carrier enumerated). | `domain::witness::tests::rn013_forget_then_any_refine_cannot_recover_the_distinction` | `CHECKED` |
| `ANA998-RN014` | Every exposed result carries verified content, dependencies, unresolved obligations, provenance and localized failures, all five sections rendered even when empty. | `domain::verification::tests::rn014_exposure_carries_all_five_sections`, `rn014_exposure_localizes_failures_and_marks_synthetic_provenance`, `rn014_exposure_refuses_an_empty_claim_id` | `CHECKED` |
| `ANA998-RN015` | A run with an unresolved obligation cannot terminate VERIFIED; the obligation surfaces as terminal `ObligationOpen`, ahead of budget and stall, over the exhaustive 64-combination gate table. | `domain::gate::tests::exhaustive_64_combinations_match_decision_table`, `rn015_success_with_open_obligation_is_not_verified` | `CHECKED` |
| `ANA998-RN016` | Endpoint composition erases a shared witness binding the natural join keeps (two bindings, one endpoint pair; a third relation forcing the erased binding). | `domain::witness::tests::rn016_endpoint_composition_erases_the_shared_binding` | `CHECKED` |
| `ANA998-RN017` | `W` of a composite is defined as the natural join over shared support variables; the join is commutative (256 pairs) and associative (4096 triples) on the stated finite carriers. Definition, not a theorem. | `domain::witness::tests::rn017_join_is_the_composition_and_is_associative_on_finite_carriers` | `DEFINITION` |
| `ANA998-RN018` | The four-vertex star with supports {0,1}, {1,2}, {2,0} is pairwise compatible, cycle rank 0, no simple cycle, and has no global state; cycle-only tests cannot see this obstruction. | `domain::witness::tests::rn018_tree_pairwise_compatible_acyclic_and_globally_incompatible` | `CHECKED` |
| `ANA998-RN019` | Joint witness rows for k independent binary comparison variables number exactly 2^k for k = 1..=6 (enumerated); a bit-dropping code has no decoder. General step is a counting argument; CSP correspondence open; novelty unclaimed. | `domain::witness::tests::rn019_joint_witness_rows_double_and_bit_dropping_codes_have_no_decoder` | `QUALIFIED` |
| `ANA998-RN020` | Every prompt-response template identifies operation, input, output, preserved distinctions, erased distinctions and verification demand; incomplete records are refused in the domain type and in the runtime template audit. | `domain::template::tests::rn020_template_audit_requires_all_six_fields`; runtime `tests/template_audit.rs::every_runtime_template_has_a_complete_rn020_audit_section` | `CHECKED` |
| `ANA998-RN021` | Validity and novelty are independent evaluation axes; all four quadrants are representable and neither is derived from the other. | `domain::evaluation::tests::rn021_validity_and_novelty_are_independent_axes` | `CHECKED` |
| `ANA998-RN022` | Evaluation provenance has four classes; independently verified is assignable only with a checker-run reference, and a checker-run reference on another class is refused. First ledger rows: [`evaluation_ledger.md`](evaluation_ledger.md). | `domain::evaluation::tests::rn022_verified_class_requires_a_checker_run` | `CHECKED` |

## Consolidated V0 & Formal Operad Scope Records (2027-01-02)

| Claim ID | Claim / Boundary | Evidence / Owner | Status |
| --- | --- | --- | --- |
| `ANA003-V0-CORR` | The 22-seat roster, Forge order (`hella -> begemot -> koroviev -> woland -> the_master`), per-turn route logging, `BudgetAccountant`, `AntibodyLedger` Rule-of-N, and `PromptGeometryV2` exist in `src/omega_engine_v0`; generic operad algebra does not yet live in `_v0`. | `src/omega_engine_v0/src/domain/{retinue,budget,antibody,prompt_geometry_v2}.rs`, `MOSCOW_OPERADS_DETERMINATION.md` | `IMPLEMENTED` / `VERIFIED_IN_REPO` |
| `ANA003-SOLVER-GAP` | Rational `(Phi_1, Gamma_2)` functionals, Hodge decomposition, and L1 simplicial dual solvers exist in `src/omega_engine_v0_runtime/crates/{omega_solvers,omega_functional}` but are not yet wired into `_v0::app::forge` (`experiments.rs` runs `GF(2)` repairs). | `src/omega_engine_v0_runtime/crates/{omega_solvers,omega_functional}`, `src/omega_engine_v0/src/app/forge.rs` | `OPEN_OBLIGATION` (`P0-1`, `P0-2`) |
| `ANA003-DPO-LIMIT` | `ConcreteHintDPO.lean` constructs pushout mediators and checks uniqueness only in the fixed full-source environment with root-only complement; unrestricted DPO confluence, general Rust/JSON/Python interpreter equivalence, and HoTT deliverables are not established. | `omega_engine_woland/documentation/formal_operad_contract.md` (consolidated in [`docs/002_operating_calculus.md`](docs/002_operating_calculus.md)) | `UNRESOLVED` (`P3-2`, `P3-3`) |
| `ANA003-WSC17` | Runtime-to-model seat-cover correspondence (`WSC-17`) and cross-domain structural transfer remain open obligations. | `docs/002_operating_calculus.md`, `paper_foundation.md` | `OPEN_OBLIGATION` (`P3-1`, `P3-4`) |

