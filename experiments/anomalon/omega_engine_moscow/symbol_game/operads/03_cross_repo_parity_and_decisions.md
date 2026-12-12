# Moscow Operads: Cross-Repo Parity Register, Decisions & Negative Controls

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Inspected claim ledgers (`experiments/pfp/operads/paper_claim_ledger.md`, `atlas/papers/008_proposal_fidelity_protocol/operads/paper_claim_ledger.md`), decision registers (`experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md`, `experiments/anomalon/operads/DESIGN.md`, `experiments/anomalon/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md`), and retained negative-control reports.
- **`supplies_terms`:** Single status register for `OP-01`..`OP-24`, `OP-DEC-01`..`06`, `OBS-03`..`06`, `OBS-10`, `W-02`/`W-03`, and the six mandatory negative/null controls.
- **`Receipt`:** Each row distinguishes design selection (`CLOSED` / `OPEN`), formal derivation, and executed test verification.

---

## 1. Claim Family Register (`OP-01`..`OP-24`)

| Claim Range | Summary | Current Baseline Status | Canonical Consolidation Target |
|---|---|---|---|
| `OP-01`..`OP-12`, `OP-13a`, `OP-14`, `OP-17` | Closed `C_10`, structural `is_identity`, planar `graftAt` & unit/associativity laws, op-local refusal monotonicity, `AgentSlice` closure, zero-float residual contractivity, somatic decay, Treg $\tau=2/5, N \ge 3$, `AuthorityEffect: None` | `DERIVED_LEAN` / `VERIFIED_PYTHON` / `VERIFIED_RUST` in `experiments/pfp/operads/` (`52` theorems in `PfpOperads.lean`, `39/39` Python, `26/26` Rust) | Re-exported & consolidated in `fm/lean/OmegaEngine/Moscow/Operads/` (`Planar`, `Colours`) and `omega_moscow_operads` |
| `OP-13b`, `OP-15`, `OP-16` | `CheckedFalsePositive` intake validation & deduplication, deterministic `OpResolver` (`id_c`, tie-break, `max_ops`), byte-exact FIPS 180-4 SHA-256 & sorted ASCII JSON (`parity_vectors.json`) | `VERIFIED_PYTHON` / `VERIFIED_RUST` in `experiments/pfp/operads/` | Mirrored in `omega_moscow_operads::parity` and `tests/parity_vectors.rs` |
| `OP-18` | 8 settled `Base.sub` subcolours, erasure functor, `OI2_PORT`/`OI5_REFINES` swap falsifier, 5-axis `LifecycleFacets` (`TermsFacet`) | `DERIVED_LEAN` (`Subcolours.lean` `40` theorems, `4` `par_assoc` used `Classical.choice`) / `VERIFIED_PYTHON` / `VERIFIED_RUST` (`17` parity cases) | Constructive `par_assoc` without `Classical.choice` in `OmegaEngine.Moscow.Operads.Subcolours` + `omega_moscow_operads::subcolours` |
| `OP-19` | 4-polarity core (`constructive`, `interrogative`, `corrective`, `gate`), Law 4/Law 8, fail-closed `ImmuneScreenPort` | Landed (`LEAN4_AND_RUST_VERIFIED` in `derivation_dag.json`; `v0.0` baseline was `OPEN`); implemented in `OmegaEngine.Moscow.Operads.Polarized`, `pfp_operads/families/immune_port.rs`, and `omega_moscow_operads` | Consolidated in `fm/lean/OmegaEngine/Moscow/Operads/Polarized.lean`, `code/rust/omega_engine/moscow/operads/`, and `dag/derivation_dag.json` (`DER-OP-19`) |
| `OP-20` | Single-source `operad_canon.json` drift gate, 4-wing slice manifests, cross-host skill mirror parity | Landed (`RUST_VERIFIED` in `derivation_dag.json`; `v0.0` baseline was `OPEN`); `OBS-03`, `OBS-04`, `OBS-10` implemented in World B & World C, skill mirrors synced in `anomalon` | Consolidated across `code/rust/protocol/{operad_canon,operads}/`, `code/rust/math/operad_theory/`, `anomalon/omega_engine/operads/skills/`, and `dag/derivation_dag.json` (`DER-OP-20`) |
| `OP-21` | Bounded host dispatch, 48-family parity (`45 + 3`), DDC tapes, `WolandSwarmOperad` composition | Landed (`RUST_VERIFIED` in `derivation_dag.json`; `v0.0` baseline was `OPEN`); `45 + 3 = 48` hosted+CLI in `code/rust/protocol/pfp_operads/` (`wf19.rs`, `wf41.rs`, `wf51.rs`) and `WolandSwarmOperad` in `omega_moscow_operads` | Consolidated in `code/rust/protocol/pfp_operads/families/`, `code/rust/omega_engine/moscow/operads/src/woland_swarm_operad.rs`, and `dag/derivation_dag.json` (`DER-OP-21`) |
| `SW-01`, `SW-02` | Quotient factorization, coordinate-sum obstruction, witness tower `demandStep`, `AuthorityEffect.none` | Landed (`LEAN4_VERIFIED` in `derivation_dag.json`) | Consolidated in `fm/lean/OmegaEngine/Moscow/Operads/WolandSwarm.lean`, `experiments/woland_swarm/lean4/WolandSwarm*.lean`, and `dag/derivation_dag.json` (`DER-SW-01`, `DER-SW-02`) |
| `WOL-OP-01`..`05` | `SwarmSpecialization` narrowing, bounded `SkillOperandV1` & `TwoSignalScreen`, `OperationalWorkflowQuotient`, `GateIdeal` + `ExplicitInputAction`, 3-state `BudgetLedger` | Landed (`WOL-OP-01`..`03` `LEAN4_AND_RUST_VERIFIED`, `WOL-OP-04` `LEAN4_VERIFIED`, `WOL-OP-05` `RUST_VERIFIED` in `derivation_dag.json`) | Implemented in `fm/lean/OmegaEngine/Moscow/Operads/WolandSwarm.lean`, `code/rust/omega_engine/moscow/operads/`, `code/rust/protocol/operads/`, and `dag/derivation_dag.json` (`DER-WOL-OP-01`..`05`) |
| `OP-22`..`OP-24` | Arbitrary symmetric permutation equivariance (`OP-22`), arbitrary external executor behavioral equivalence / LLM safety (`OP-23`), operational/DAG self-promotion (`OP-24`) | Permanent **`NONCLAIM`** | Explicitly quarantined in `IMAGINED` / `NONCLAIM` DAG buckets and `AuthorityEffect: None` |

---

## 2. Human Decisions (`OP-DEC-01`..`06`) & Live Seam Defects (`OBS-*`, `W-*`)

| ID | Topic | Selected Posture / Landed Implementation | Affected Crates / Files |
|---|---|---|---|
| **`OP-DEC-01`** | Oracle vs. workspace convergence | Closed: keep `experiments/pfp/operads/` as isolated reference oracle; converge live workspace crates via Cargo edges & `omega_moscow_operads` | `experiments/pfp/operads/`, `code/rust/omega_engine/moscow/operads/` |
| **`OP-DEC-02`** / **`D-wo_005-1`** | Rust ownership | Closed: live `code/rust/protocol/` supersedes `experiments/pfp/code/rust/`; `code/rust/anomalon/` Phase-1 snapshot stays frozen | `code/rust/protocol/*`, `experiments/pfp/pfp_core/workflow_families/` |
| **`OP-DEC-03`** | `pfp_operads` immune cycle | Closed: `pfp_operads` owns narrow `ImmuneScreenPort` (`families/immune_port.rs`) with zero EIS crate dep; `families/immune.rs` stays deprecated compatibility shim | `code/rust/protocol/pfp_operads/families/immune_port.rs`, `anomalon/.../pfp_operads/` |
| **`OP-DEC-04`** | `WF19`, `WF41`, `WF51` hosting | Landed: `wf19.rs`, `wf41.rs`, `wf51.rs` hosted in `pfp_operads` (`45 + 3 = 48/48` parity), delegating immune checks via `ImmuneScreenPort` | `code/rust/protocol/pfp_operads/families/`, `anomalon/.../pfp_operads/` |
| **`OP-DEC-05`** / **`OBS-03`** | Open `OperadColour::new` & `id_*` | Landed: `OperadColour::try_admit` (`UNDECLARED_COLOUR`) + structural `OperationKind::Identity` check implemented while preserving compatibility callers | `code/rust/math/operad_theory/foundation/{colour,operation}.rs`, `anomalon/.../omega_operad_theory/` |
| **`OBS-04`** | `types.rs` `"CP"` & `Status::Proposed` | Landed: settled `"CP"` -> `"CM"`, aligned `operand_colour` to `C_10`, separated `obstruction_class`, matched `canon.rs` invariant, added `lifecycle_terms`, regenerated `operad_canon.json` | `code/rust/protocol/operad_canon/`, `anomalon/.../omega_operad_canon/` |
| **`OBS-05`** | Silent `continue;` in `operand.rs` | Landed: `select_operands_for_injection_checked` (`OperandFilterRefusal`) aligned across World B and World C `anomalon` | `code/rust/runtime/symbol_host_runtime/operand.rs`, `anomalon/.../omega_symbol_game_runtime/src/operand.rs` |
| **`OP-DEC-06`** / **`OBS-10`** | `f64` in `skill_garden.rs` | Landed: replaced `f64` `span_days` & `max_candidate_fraction` with integer microseconds & `BigRational` cross-multiplication; added `omega_operad_canon` dep | `code/rust/protocol/operads/`, `anomalon/.../omega_operads/` |
| **`W-02` / `W-03`** | Canonical JSON & import path | Landed: `omega-canonical-v1` and `rfc8785-jcs`; fixed `anomalon/omega_engine_woland/infrastructure/live_openrouter_transport.py:9` direct import from `domain.bounded_contexts.verification.contracts.pfp_runtime` | `anomalon/omega_engine_woland/`, `anomalon/omega_engine/pfp/` |

---

## 3. Six Mandatory Negative & Null Controls

Every operad specification, paper section, and swarm wiring design operates under these six retained controls:

1. **`WF52` (`experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md`):** `0/24` live runs free of mathematical errors (`88/100` peak) + `NATIVE_BINARY_CHANGED` custody drift.
2. **`WF53` (`experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md`):** Offline `pfp_eis_pciv_regulated` equals `direct_with_public_checks` (`0` delivery delta; Signal 2 danger only).
3. **`GUEST_SHOWCASE_V1RC` (`experiments/pfp/docs/GUEST_SHOWCASE_V1RC.md`):** 6-arm sealed replay records zero holdout delta (`full loop == PFP alone`).
4. **`R2`–`R4` (`anomalon/omega_engine_woland/documentation/absorbed_swarm_experiments.md`):** In-prompt mathematical guidance measured `-0.001` delta versus `+0.268` for deterministic host enforcement.
5. **`14.30x COPP-v2-COMPACT` (`anomalon/omega_engine/pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml`):** `18,162 -> 1,270` token compression checked lexical flags only and marked an empty output `passed=true` (`LEXICAL_COMPRESSION_NOT_VERIFICATION`).
6. **`omega_sandbox IsolationUnavailable` (`code/rust/protocol/sandbox/`):** World B fails closed on both POSIX and Windows with `IsolationUnavailable`; World C implements Windows Restricted Token / Job Objects while keeping POSIX fail-closed.

---

## 4. Claim Hygiene Summary

1. **What this register supports:** A single reconciled ledger of decisions, live seam defects, `OP-01`..`OP-24` statuses, and negative controls across `omega_codex_1` and `anomalon`.
2. **What it does not support:** That `OPEN` defects or downstream code repairs have already passed compilation/tests in this milestone (`M1a`), or any claim of positive LLM performance delta.
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, all open cross-repo operad decisions and negative controls are mapped 1:1 to their target owners without suppressing negative evidence.
4. **Next test needed:** Execute the Milestone M3–M7 Lean, Cargo, pytest, and host-parity verification suites sequentially.
