# Moscow Operads: Cross-Repo Source Map and Reconciliation

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Direct read-only inspection of `omega_codex_1` (`75da14856a25f5d0e4229ddd903a410cd3f0656e`, including PR `#1130` `6bb3c74792ed40acd5ee9ab5dd481d4a91855fc7`) and sibling `C:\Users\a343o\source\repos\anomalon` (`0df7762d6c`, `#1792`).
- **`supplies_terms`:** Complete reconciliation of every operad documentation strand, formal model, Rust crate, Python package, and skill tree across World A (`experiments/pfp/`, `experiments/anomalon/`), World B (live `code/rust/` and `fm/lean/`), and World C (`C:\Users\a343o\source\repos\anomalon`).
- **`Receipt`:** Inventory claims hold only against inspected file paths; runtime status requires explicit command receipts.

---

## 1. Preserved Existing Documentation & Upstream Sources

No pre-existing operad document or manifest is deleted or overwritten destructively (`R1`, `R5`). Every historical and active source below retains its path and identity with a pointer back to [`README.md`](README.md):

| Source Strand | Location on Disk | Role in Consolidated Architecture | Preservation Rule |
|---|---|---|---|
| **Moscow Operads Component Design** | [`../../operads/DESIGN.md`](../../operads/DESIGN.md) | Phase 1/2 component design (`ImmuneScreenPort` v0.1, `BigRationalThresholdGateV1`, Three-World reconciliation, `OP-DEC-01`..`06`) | Preserved with canonical pointer header; `DECOMPOSITION_MANIFEST.yaml` count sync follows code stabilization |
| **Moscow System & Retinue Maps** | [`../../README.md`](../../README.md), [`../../MOSCOW_SYSTEM_MAP.md`](../../MOSCOW_SYSTEM_MAP.md), [`../../DESIGN_FILE_MAP.yaml`](../../DESIGN_FILE_MAP.yaml) | Seven-component architecture and Woland-to-PFP mediated LLM path | Preserved with canonical pointer entries |
| **OEOP Education Strand** | [`../../002_oeop/README.md`](../../002_oeop/README.md), [`../../002_oeop/00_current_source_map.md`](../../002_oeop/00_current_source_map.md), `atlas/00..29`, `levels/00..10`, `lean4/WasOperads.lean` | 29 atlas chapters, 11 curriculum levels, historical defect catalogue (`atlas/12`), polarized spec (`atlas/13`), resolver & inventory specs (`atlas/26`–`27`), `WasOperads.lean` (`111` lines) | Preserved in place with canonical pointer header; folded into Stratum 2–3 specs and `OmegaEngine.Moscow.Operads` |
| **PFP Operads `v0.0` + `OP-18` Kernel** | [`../../../pfp/operads/README.md`](../../../pfp/operads/README.md), [`../../../pfp/operads/paper.md`](../../../pfp/operads/paper.md), [`../../../pfp/operads/docs/`](../../../pfp/operads/docs/00_source_map_and_reconciliation.md) | Isolated `v0.0` + `OP-18` formal/parity reference oracle (`PfpOperads.lean` `52` theorems, `Subcolours.lean` `40` theorems, pure-stdlib Python `39/39`, standalone Rust `26/26`, `parity_vectors.json`) + deposited `proposal_fidelity_protocol_pfp` tree | Preserved intact as isolated reference oracle (`OP-DEC-01`) with canonical pointer headers |
| **PFP Expansion Plan & Book** | [`../../../pfp/docs/05_EXPANSION_PLAN_OPERADS.md`](../../../pfp/docs/05_EXPANSION_PLAN_OPERADS.md), [`../../book/02_operads_and_ddc.md`](../../book/02_operads_and_ddc.md) | Four-surface Rust/Python/Lean inventory and reading-edition summary | Preserved in place |
| **Woland Exact Operads & Seam Gluing** | [`../../woland/design/02_EXACT_OPERADS_AND_REUSE.md`](../../woland/design/02_EXACT_OPERADS_AND_REUSE.md), [`../../woland/design/P2_EXACT_OPERADS_AND_REUSE.md`](../../woland/design/P2_EXACT_OPERADS_AND_REUSE.md), [`../../woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md`](../../woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md) | Detailed 5-tier `operad_theory`, `PromptColour`/`OperadTree`, `NullTree`, `AnnihilatorDecoy`, `SkillOperandV1`, `OperationalWorkflowQuotient`, and `OBS-*` cross-pillar seams | Preserved in place; folded into Sections 1–3 of [`01_architecture_and_three_stratum_spec.md`](01_architecture_and_three_stratum_spec.md) |
| **Woland Swarm Consolidation** | [`../../../woland_swarm/README.md`](../../../woland_swarm/README.md), [`../../../woland_swarm/DECISION_CLOSURE_REGISTER.md`](../../../woland_swarm/DECISION_CLOSURE_REGISTER.md), `lean4/{WolandSwarmCore,WolandSwarmMachine}.lean` | 5-seat blind protocol, 7-stage perimeter, 8-letter DDC tape, 4-move witness tower, 2-signal danger gate, 3-state budget ledger, and `Terms`/`holds_on`/`supplies_terms`/`Receipt` core | Preserved in place; bridged into [`02_woland_swarm_operads_wiring.md`](02_woland_swarm_operads_wiring.md) and `OmegaEngine.Moscow.Operads.WolandSwarm` |
| **Paper 008 Collection & `018` Study** | [`../../../../atlas/papers/008_proposal_fidelity_protocol/README.md`](../../../../atlas/papers/008_proposal_fidelity_protocol/README.md), [`../../../../atlas/papers/008_proposal_fidelity_protocol/pfp/018_pfp_operadic_composition_and_bounded_ddc_repair/README.md`](../../../../atlas/papers/008_proposal_fidelity_protocol/pfp/018_pfp_operadic_composition_and_bounded_ddc_repair/README.md) | Author-review DDC code-repair study (`018_...`) and frozen `publication/` manifests | Frozen deposit bytes preserved; cross-linked to canonical [`../../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md`](../../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md) |
| **World C `anomalon` Documentation** | `C:\Users\a343o\source\repos\anomalon\omega_engine_operads\documentation\*` (`19` files incl. `typed_canonical_contracts_v1.md`, `typed_workflow_v1.md`, `host_instructions.md`), `omega_engine_woland\documentation\formal_operad_contract.md` | Canonical OEOP contracts, typed workflows, and Woland formal operad obligations (`GateIdeal`, `ExplicitInputAction`, `ExplicitGraftLaws`, `SymmetricGateQuotient`, `PlanarTree`, `SlotSelection`) | `formal_operad_contract.md` updated to point to reconstructed Lean modules in `omega_codex_1/fm/lean/OmegaEngine/Moscow/Operads/` |

---

## 2. Three-World Code, Crate, and Formalization Reconciliation

| Layer | World A (`experiments/pfp/`, `experiments/anomalon/`, `experiments/woland_swarm/`) | World B (Live `code/rust/` & `fm/lean/` in `omega_codex_1`) | World C (`C:\Users\a343o\source\repos\anomalon`) | Canonical Consolidation Home |
|---|---|---|---|---|
| **Formal Lean 4** | `experiments/pfp/operads/lean4/{PfpOperads,Subcolours}.lean`, `experiments/anomalon/002_oeop/lean4/WasOperads.lean`, `experiments/woland_swarm/lean4/{WolandSwarmCore,WolandSwarmMachine}.lean` | `fm/lean/lakefile.toml` (`leanprover/lean4:v4.33.0`), `fm/lean/Math/Tfqm/BellOperad.lean`, `fm/lean/Archive/OperadicNerve.lean` | `anomalon/lean4/lakefile.lean` (`leanprover/lean4:v4.35.0`; `research_programs/woland/*.lean` retired in `#1792`) | `fm/lean/OmegaEngine/Moscow/Operads.lean` (`OmegaEngineMoscowOperads`, `import Init` only, zero `Classical.choice`) |
| **Stratum 1 Canon** | `experiments/pfp/operads/code/pfp_operads/{colours,subcolours}.py` | `code/rust/protocol/operad_canon/` (`omega_operad_canon`) + `code/rust/core/types/` (`engine_types::ddc_op::DdcOp`) | `omega_engine/crates_rs/omega_operad_canon/` + `omega_types::ddc_op::DdcOp` | `omega_operad_canon` + `omega_moscow_operads` |
| **Stratum 2 Theory & Quotient** | `experiments/anomalon/operads/contracts.py` (`ImmuneScreenPort`, `BigRationalThresholdGateV1`) | `code/rust/math/operad_theory/` (`engine_operad_theory`) + `code/rust/protocol/operads/` (`omega_operads`) + `code/rust/protocol/obstruction_transfer/` | `omega_engine/crates_rs/omega_operad_theory/` + `omega_operads/` | `engine_operad_theory` / `omega_operad_theory` + `omega_operads` + `omega_moscow_operads` |
| **Stratum 3 Prompt & Workflow** | `experiments/pfp/pfp_core/workflow_families/` (`48` families: `45` hosted/Rust + `3` CLI) | `code/rust/runtime/symbol_host_runtime/{operad.rs,operand.rs}` + `code/rust/protocol/pfp_operads/` (`45+3=48` parity landed) | `omega_engine/crates_rs/omega_symbol_game_runtime/{operad.rs,operand.rs}` + `pfp_operads/` + `omega_woland` | `symbol_host_runtime` + `pfp_operads` + `omega_moscow_operads` |
| **Python Packages** | `experiments/pfp/operads/code/pfp_operads/`, `experiments/anomalon/002_oeop/code/`, `experiments/woland_swarm/code/woland_swarm/` | — (consumes Rust host binaries / PyO3 where configured) | `omega_engine_operads/`, `omega_engine_pfp/`, `omega_engine_woland/` | Preserved in existing packages with aligned `Terms`, `OP-18` subcolours, and direct canonical imports |
| **Host Skills** | `experiments/pfp/operads/skills/` (historical deposit); `omega_codex_1/.agents/skill_operads/` (read-only legacy host tree) | — | `anomalon/omega_engine_operads/skills/` (`DEFAULT_SOURCE_HOST`) mirrored to `.agents/`, `.claude/`, `.codex/` | Edit only `anomalon/omega_engine_operads/skills/` and mirror via `skill_mirror_cli` + `sync_cross_host_skills.py --check` |

---

## 3. Frozen Boundaries That Must Not Be Mutated

1. **Frozen Phase-1 Snapshot (`code/rust/anomalon/`):** Moved under `code/rust/anomalon/omega_engine/` in `#1127` and paired 1:1 with the 1,232-row SHA-256 `code/rust/anomalon/inventory.tsv` verified by `experiments/anomalon/tests/test_wave0_spine_and_transport.py`. Must stay frozen untouched.
2. **Frozen 008 Author-Review Deposits:** `atlas/papers/008_proposal_fidelity_protocol/pfp/publication_catalog.json`, `pfp/publication/manifest.json`, `pfp/publication/author_review_2026_10_23/manifest.json`, and `pfp/018_pfp_operadic_composition_and_bounded_ddc_repair/{paper.md,paper_claim_ledger.md}` stay byte-identical.
3. **Root DAG Promotion Firewall (`OP-24`):** Root `dag/derivation_dag.json` and `dag/derivations/` stay untouched; canonical operad derivations belong in `experiments/anomalon/moscow/operads/dag/` until explicit human promotion.
4. **Unrelated QM Working Tree:** `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/` in `omega_codex_1` and pre-existing deletions / `majorana_fock_algebra.rs` in `anomalon` stay untouched.

---

## 4. Claim Hygiene Summary

1. **What this map supports:** A verified cross-repo inventory reconciling every operad documentation, formal, Rust, Python, and skill artifact across Worlds A, B, and C without destructive cleanup.
2. **What it does not support:** Execution or compilation of downstream code changes, or promotion into root `dag/derivation_dag.json`.
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, every legacy and live operad surface has a named canonical home and a preserved in-place source reference.
4. **Next test needed:** Execute `tests/test_moscow_operads_docs.py` to confirm all referenced local paths and manifest records resolve on disk.
