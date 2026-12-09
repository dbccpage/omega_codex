# PFP EIS Migration Plan (`v0.0` Core Architecture & Reconciliation)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Read-only source provenance pinned below; zero files created inside `experiments/pfp/eis/` yet (`experiments/pfp/eis/` remains an untouched placeholder until human approval); zero mutations to `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/`.

---

## 1. Purpose and Migration Objective

This plan specifies the `v0.0` reconstruction of the **Epistemic Immune System (`experiments/pfp/eis/`)** from `proposal_fidelity_protocol_pfp`, `anomalon`, and [`education/9_omega_engine_documentation/009_oeeis/`](../../../education/9_omega_engine_documentation/009_oeeis/README.md).

Rather than bulk-copying 270+ legacy files or biological metaphors as unverified prose, `v0.0` extracts a clean, deterministic, zero-float, tri-language kernel (**Lean `4.33.0` + Python `3.12` + standalone offline Rust**) implementing the core immune invariants and wiring cleanly into [`experiments/pfp/operads/`](../operads/README.md) via a fail-closed `ImmuneScreenPort`.

---

## 2. Pinned Read-Only Source Reconciliation

| Source Repository / Tree | Pinned SHA / Snapshot | Observed Scope & File Counts | Key Findings from Direct Inspection |
|---|---|---|---|
| `proposal_fidelity_protocol_pfp` (`eis/`) | `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` | `272` files (`antibodies/` 122, `tests/` 52, `antiskills/` 25, `domain/` 25, `use_cases/` 18, `infrastructure/` 14, `receipts/` 8, `documentation/` 2, `entrypoints/` 2, `frontend/` 2, `__init__.py` 1, `controllers/` 1) + `pfp_core/{immune_host.py,immunity.py}` | Base clean-architecture EIS layout (`domain/`, `use_cases/`, `infrastructure/`, `antibodies/`, `antiskills/`). |
| `anomalon` (`omega_engine_epistemic_immune_system/`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `289` files (`0` files unique to `pfp:eis/`; `+17` files unique to `anomalon`) | **Strict superset** of `pfp:eis/`. Key `+17` additions: `domain/host_health.py`, `domain/normalize.py`, `antibodies/antibodies_log.md`, `antiskills/admitted/truth_boundary_v2/woland-engineering-v1.activation-profile.json`, and 12 regression tests (`test_activation_independence_witness.py`, `test_activation_receipt_transplant.py`, `test_two_signal_single_table.py`, `test_pharmacy_role_partition.py`, `test_pharmacy_antibody_id_validation.py`, `test_normalized_matcher.py`, `test_native_allostery_clonal_golden.py`, `test_ar004_promotion.py`, etc.). |
| `anomalon` Rust crates (`omega_epistemic_immune_system`, `pfp_immune`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `omega_epistemic_immune_system` (`24` files: `activation`, `allostery`, `anti_skill`, `authorization_envelope`, `capability_registry`, `clonal_selection`, `danger_gate`, `formulary`, `host_checks`, `host_health`, `independence`, `normalization`, `pfp_turn_loop`, `pharmacy_search`, `regulation`, `signal_gate`, `thymus`) + `pfp_immune` (`5` files: `lib.rs`, `main.rs`, `parity_tests.rs`, `wire_reader.rs`) | `omega_epistemic_immune_system` implements the core Rust immune domain (plus synthetic `BoundaryRecord*` test boilerplate); `pfp_immune` implements an exact rational (`BigRational` / `WireRational`) JSON `decide` wire protocol. |
| Local `009_oeeis` Docs & Lean Sketch | Checked-in `omega_codex` tree | [`00_current_source_map.md`](../../../education/9_omega_engine_documentation/009_oeeis/00_current_source_map.md), [`levels/README.md`](../../../education/9_omega_engine_documentation/009_oeeis/levels/README.md) (Levels `00`–`10`), [`oeeis_notes.md`](../../../education/9_omega_engine_documentation/009_oeeis/oeeis_notes.md), [`oeeis_anti_skills_and_mutation_gaps.md`](../../../education/9_omega_engine_documentation/009_oeeis/oeeis_anti_skills_and_mutation_gaps.md), [`EpistemicImmuneSystem.lean`](../../../education/9_omega_engine_documentation/009_oeeis/lean4/EpistemicImmuneSystem.lean) (`122` lines) | Documents the 11-level curriculum, self-panel diversity bug (`1,000` entries built from only `40` distinct base contents), 5 mutation test gaps (`GAP-MUT-01..05`), and stale `claim_status: verified` stamps. |

---

## 3. Seven Legacy EIS Defects & Divergences Fixed from Day One

1. **Empty Self-Panel Bypass:**
   - *Legacy defect:* `009_oeeis/00_current_source_map.md` notes a seeder path writing `provisional` when `self_panel` is empty, and `EpistemicImmuneSystem.lean:53` returns `ThymusVerdict.admitted` on `specs = []`.
   - *`v0.0` fix:* Require a non-empty, sealed self-panel (`distinct_base_contents >= min_distinct_floor`); an empty panel fails closed with `EMPTY_SELF_PANEL`.
2. **Self-Panel Diversity Inflation:**
   - *Legacy defect:* `oeeis_notes.md` documents `self_panel.json` holding `1,000` entries generated from only `40` distinct base contents repeated `25x` with synthetic `-- index NNN hash_mod_M` trailers.
   - *`v0.0` fix:* Compute `distinct_base_contents` after canonical trailer stripping and expose the true distinct count alongside raw entry count so coverage cannot be overstated.
3. **Innate Barrier vs. Learned Failure-Class Split (`FailureClass` Divergence):**
   - *Legacy divergence:* `009_oeeis/levels/level_00` (`pharmacy.rs` / `failure_classes.py`) defines 12 **innate barrier classes** (`SelfCertification`, `FakeReceipt`, `ConclusionPreload`, `SchemaSemanticLaundering`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `PersonaAuthorityLeak`, `PrivateCotDependency`, `VersionDuplication`, `DetectRepairCoupling`), whereas `anomalon:omega_epistemic_immune_system/src/anti_skill.rs` defines 12 **learned anti-skill failure classes** (`SemanticHallucination`, `ApproximateContradiction`, `ToyPromotion`, `UnmechanizedProofClaim`, `SelfContradiction`, `DualityGapNonZero`, `BoundaryLeakage`, `UnboundPortAssumption`, `CounterfeitExactness`, `SycophanticAgreement`, `StructuralNonFit`, `StaleCensusReference`).
   - *`v0.0` fix:* Model both closed enums explicitly and separately (`InnateBarrierClass` vs `AntiSkillFailureClass`) rather than collapsing them.
4. **Treg Threshold & In-Place Mutation Conflict:**
   - *Legacy divergence:* `omega_epistemic_immune_system` mutates `AntiSkillStatus::Suspended` directly at `false_positives / total > 10%`; `experiments/pfp/operads/` uses exact `tau = 2/5` (`5 * U > 2 * N`, `N >= 3`); Level 08 (`AnergyProposalV1`) specifies that detectors never self-suspend and instead emit proposals to an external epoch queue.
   - *`v0.0` fix:* Parameterize exact rational threshold `tau = Ratio(num, den)` (`N >= min_samples`), emit non-mutating `AnergyProposal` receipts (`AuthorityEffect: None`), and separate proposal generation from external human-ratified status transitions.
5. **`TWO_SIGNAL_COLLAPSE` and Receipt-Transplant Attacks:**
   - *Legacy defect:* Copying Signal 2 (danger signal) from Signal 1 or model output collapses two-signal protection; reusing an old human decision receipt across modified rule bytes enables receipt-transplant bypasses.
   - *`v0.0` fix:* Enforce distinct provenance between Signal 1 and Signal 2 (`TWO_SIGNAL_COLLAPSE` refusal), bind every external human decision receipt to the exact SHA-256 of the canonical rule bytes and operational scope (`RECEIPT_TRANSPLANT_REFUSED`), and require `>= 3` pairwise-independent host observations (`ObservationSupportPolicy`).
6. **Unicode Normalization & Trojan Source Gaps (`GAP-MUT-03`, `ANTI-NFKC-CONFUSABLE-TRAP`):**
   - *Legacy gap:* Testing only `U+202E` leaves isolate controls (`U+2066..U+2069`) unguarded, and NFKC silently folds distinct mathematical variables (`U+1D6C2 -> U+03B1`).
   - *`v0.0` fix:* Normalize with strict NFC + explicit bidi/isolate control scanner (`U+202A..202E`, `U+2066..2069`) + explicit `MANUAL_CONFUSABLES` table.
7. **Boilerplate / External Deps / Vocabulary Hygiene:**
   - *Legacy defect:* Rust crates contain synthetic `BoundaryRecord*` stubs, external crates, and `admission` terminology.
   - *`v0.0` fix:* Standalone zero-dep `std`-only Rust crate (`#![forbid(unsafe_code)]`, zero floats), zero-float Python `Fraction`/`int`, core-only Lean `4.33.0` (`import Init`), and **`terms`** (`holds_on`, `ExternalTermsStatus`, `HumanTermsDecision`) everywhere in new code and prose (documenting legacy `admission` field mappings explicitly in `docs/`).

---

## 4. Target `v0.0` Directory & Tri-Language Scope (`experiments/pfp/eis/`)

When approved and executed, the `eis/` migration creates the exact requested structure:

```text
experiments/pfp/eis/
├── README.md                    # Scope, offline replay commands, non-landing boundary
├── paper.md                     # v0.0 EIS architectural & formalization paper
├── paper_claim_ledger.md        # EIS-01..EIS-NN claim-to-evidence ledger
├── docs/
│   ├── 00_source_map_and_reconciliation.md
│   ├── 01_architecture_v0.md
│   └── 02_roadmap_v0_to_v1rc.md
├── lean4/
│   ├── README.md
│   └── PfpEis.lean              # Standalone core-only Lean 4.33.0 (import Init only)
└── code/
    ├── pfp_eis/                 # Pure stdlib zero-float Python 3.12 package
    ├── tests/                   # Unit, adversarial, AST zero-float & parity_vectors.json
    └── rust/                    # Standalone [workspace] zero-dep Rust crate
```

### Tri-Language `v0.0` Kernel Responsibilities
- **Lean `4.33.0` (`lean4/PfpEis.lean`, `import Init` only, zero `sorry`/custom axioms):**
  - Closed `InnateBarrierClass` (12), `AntiSkillFailureClass` (12), `ImmuneRole` (7 separated roles), `AntiSkillStatus` (`proposed | candidate | termsBound | anergic | retired`), `HitDisposition` (`finding | hold | refuse`), `AuthorityLevel` (`blockingGate | diagnosticOnly`).
  - Non-empty sealed Thymus negative selection theorem (`thymus_rejects_empty_panel`, `thymus_rejects_self_match`).
  - Two-Signal conjunction & `TWO_SIGNAL_COLLAPSE` non-activation theorem + `Provisional` (`Candidate`) `FINDING`-only scope theorem (`candidate_cannot_emit_blocking_refusal`).
  - Independent observation support floor (`support >= 3` cannot be crossed by correlated duplicate keys).
  - Exact integer/rational Treg non-self-suspension theorem (`AnergyProposal` only, `authorityEffect = "None"`).
  - Non-transplant human terms theorem (human ratification on `ruleHash_1` never authorizes `ruleHash_2 != ruleHash_1`).
- **Python (`code/pfp_eis/`) & Standalone Rust (`code/rust/`):**
  - `types.py` / `types.rs`: closed enums, `Terms`, `RefusalCode`, `Ok`/`Refusal` ROP results.
  - `normalize.py` / `normalize.rs`: NFC + Trojan Source bidi/isolate detector (`U+202A..202E`, `U+2066..2069`) + `MANUAL_CONFUSABLES`.
  - `innate.py` / `innate.rs`: 12 innate pharmacy barriers (`CLEAN_REPORT_IS_NOT_TERMS`) + role-partition enforcement (forbidding adjunct repair fields on specs/decisions/hits).
  - `thymus.py` / `thymus.rs`: `SelfPanel` with synthetic trailer stripping, `distinct_base_contents` floor, and `FixturePolarityMap` (`must_match` vs `must_not_match`).
  - `activation.py` / `activation.rs`: Two-Signal Danger Gate (`TWO_SIGNAL_COLLAPSE` guard), `ObservationSupportPolicy` (`>= 3` independent host correlation keys), `AllostericQuorum` (`k >= 2`), and exact `pfp_immune::decide` wire adapter (`WireRational` parity).
  - `clonal_treg.py` / `clonal_treg.rs`: exact rational (`Fraction` / `Ratio { num: i64, den: u64 }`) clonal affinity & somatic decay + non-mutating `TregSupervisor` emitting `AnergyProposal` receipts.
  - `custody.py` / `custody.rs`: `HumanTermsDecision` SHA-256 rule-byte & scope verification (anti-transplant), four-party authorship receipts (`problem`, `carrier`, `candidate`, `verifier`), and `ImmuneScreenPort` exported to `experiments/pfp/operads/`.
  - `parity_vectors.json`: shared cross-language vectors covering innate scan, Trojan Source/confusables, Thymus self-match/empty-panel, `TWO_SIGNAL_COLLAPSE`, correlated vs independent support `>= 3`, `pfp_immune::decide` wire compatibility, Treg boundaries, and receipt transplant refusal.

---

## 5. Proposed `/swarm` Execution Roster (Not Launched — Awaiting Review)

When approved, execution uses the same non-overlapping 8-seat swarm pattern verified on `operads/`:
1. `scaffolder`: creates `experiments/pfp/eis/` subdirectories + `docs/00..02` only.
2. `source-auditor` (read-only): audits `pfp@7f3eb7d:eis/`, `anomalon@98fca6e:omega_engine_epistemic_immune_system/` + Rust crates + `009_oeeis/` and posts exact canonical tables/schemas.
3. `lean-author`: owns `experiments/pfp/eis/lean4/` only (standalone `lean` `4.33.0`, never `lake build`).
4. `python-author`: owns `experiments/pfp/eis/code/pfp_eis/` and `experiments/pfp/eis/code/tests/` (including `parity_vectors.json`).
5. `rust-author`: owns `experiments/pfp/eis/code/rust/` only (`cargo test --offline` + `clippy`, matching `parity_vectors.json`).
6. `paper-author`: owns `experiments/pfp/eis/{README.md, paper.md, paper_claim_ledger.md}` only, written strictly from verified tool outputs.
7. `verifier` (read-only): runs all 6 independent gates (layout/scope, standalone `lean` + `#print axioms`, Python tests + zero-float AST scan, Rust offline tests + `clippy` + zero-`f32`/`f64`, parity vectors, and claim hygiene/links).
8. `monitor`: stall monitor.

---

## 6. Human Review Checkpoints (`E-01`–`E-05`)

| Decision ID | Question Requiring Human Choice | Options | Default Recommendation |
|---|---|---|---|
| **E-01** | Default `TregSupervisor` threshold across `operads/` and `eis/` | **(A)** Parameterized `TregConfig` supporting both `tau = 2/5, N >= 3` (`operads` profile) and `tau = 1/10, N >= 5` (`strict_eis` profile); **(B)** Force one global constant. | **(A)** Preserves exact compatibility with both `operads/` `OP-13` and `omega_epistemic_immune_system`. |
| **E-02** | Rust crate layout for `eis/` | **(A)** Standalone crate at `experiments/pfp/eis/code/rust/` (`[workspace]`, zero external deps) for `v0.0`; **(B)** Merge `operads/` and `eis/` into one `experiments/pfp/code/rust/` workspace now. | **(A)** Keeps `operads/` untouched while `eis/` matures, with optional Day-5 path dependency or JSON port. |
| **E-03** | Antibody/anti-skill fixture corpus size in `v0.0` | **(A)** Curated representative fixture bank (12 innate classes + 5–8 representative antibodies + adversarial near-misses); **(B)** Port all `122` JSON files from `eis/antibodies/` in `v0.0`. | **(A)** Prevents bulk-copying unverified historical JSONs in `v0.0`; catalog remaining antibodies via manifest in `v1.0RC`. |
| **E-04** | Execution order vs `operads/` Days 2–7 | **(A)** Build `eis/` `v0.0` Day-1 baseline now so `operads/` Day 3 (`OP-19`) wires into a real `eis/` package; **(B)** Execute `operads/` Day 2 first, then `eis/` `v0.0`. | **(A)** Executing `eis/` `v0.0` next gives `operads/` Day 3 a real verified `ImmuneScreenPort` target. |
| **E-05** | Language targets for `eis/` `v0.0` | **(A)** Lean `4.33.0` + Python `3.12` + standalone Rust (`1.99.0`); **(B)** Also add C# or TypeScript in `v0.0`. | **(A)** Matches `operads/` `v0.0` and keeps cross-language parity tight across the 7-day timeline. |

---

## 7. Claim Discipline Summary

1. **What this plan supports:** Complete source reconciliation (`pfp@7f3eb7d1:eis/`, `anomalon@98fca6ef:omega_engine_epistemic_immune_system/`, Rust `omega_epistemic_immune_system`/`pfp_immune`, and `009_oeeis/`), seven concrete legacy defects to fix, target `v0.0` layout, swarm ownership split, and 5 human decision points.
2. **What it does not support:** Creation of any file inside `experiments/pfp/eis/`, execution of any `eis/` tests or Lean proofs, or approval to launch the swarm.
3. **Narrowest defensible claim:** Documents the unexecuted `v0.0` migration architecture and open human choices for `experiments/pfp/eis/`.
4. **Next step needed:** Human review of Checkpoints **E-01**–**E-05** and [`04_eis_v0_to_v1rc_7day_plan.md`](04_eis_v0_to_v1rc_7day_plan.md) before creating files or launching the swarm.
