# Proposal Fidelity Protocol (`experiments/pfp/`) Hub

This file is the omega_codex hub README from before the 2026-12-03 deposit. It differed from the imported repository README, which remains at [`../README.md`](../README.md). The other twelve differing paths are beside it. See [`../IMPORT.md`](../IMPORT.md).

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`):** Staged reconstruction workspace for the Proposal Fidelity Protocol (PFP) and Symbol Game inside `omega_codex`; all results hold only on declared `terms` and nothing here lands in `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/` without explicit human review.

---

## 1. Directory Index

| Subdirectory | Role & Current State | Key Entry Points |
|---|---|---|
| `operads/` | **`v0.0` Core Verified** — closed `C_10` planar/polarized operad kernel in Lean `4.33.0`, zero-float Python `3.12`, and zero-dep offline Rust `1.99.0`. | [`operads/README.md`](operads/README.md), [`operads/paper.md`](operads/paper.md), [`operads/paper_claim_ledger.md`](operads/paper_claim_ledger.md) |
| `eis/` | **Placeholder (`v0.0` Planned)** — Epistemic Immune System (12 innate barrier classes, 7 separated roles, Thymus negative selection, Two-Signal Danger Gate, Treg). | [`eis/README.md`](eis/README.md), [`03_eis_v0_migration_plan.md`](plans/03_eis_v0_migration_plan.md), [`04_eis_v0_to_v1rc_7day_plan.md`](plans/04_eis_v0_to_v1rc_7day_plan.md) |
| `pciv/` | **Placeholder (`v0.0` Planned)** — Prompt Civilization (content-addressed genomes, Two-Graph lineage, canalized forge, `(1/2)^d` retro-inheritance, Pareto & PageRank over `Q`, event logs). | [`pciv/README.md`](pciv/README.md), [`05_pciv_v0_migration_plan.md`](plans/05_pciv_v0_migration_plan.md), [`06_pciv_v0_to_v1rc_7day_plan.md`](plans/06_pciv_v0_to_v1rc_7day_plan.md) |
| `actors/` | **Placeholder (`v0.0` Planned)** — 4-wing `AgentSlice` manifests (`Techne`, `Panepistimion`, `Ooutwire`, `Thanatos`) & generic base swarm runtime without lore. | [`actors/README.md`](actors/README.md), [`02_sibling_pillars_migration_plans.md`](plans/02_sibling_pillars_migration_plans.md) |
| `institutions/` | **Placeholder (`v0.0` Planned)** — Councils, deliberation receipt chains (`AuthorityEffect: None`), anti-capture checks, and human promotion firewall. | [`institutions/README.md`](institutions/README.md), [`02_sibling_pillars_migration_plans.md`](plans/02_sibling_pillars_migration_plans.md) |
| `workflows/` | **Placeholder (`v0.0` Planned)** — Tier-A protocol loops, 8-letter DDC tapes (`E, R, C, I, Λ, D, M, T`), bounded repair/fuel, and append-only replay ledgers. | [`workflows/README.md`](workflows/README.md), [`02_sibling_pillars_migration_plans.md`](plans/02_sibling_pillars_migration_plans.md) |
| `pfp_data/` | **Combined Run Corpus (`33` files)** — `28` combined PFP Markdown records + `5` YAML seed packets moved from `experiments/pfp_data/`. The root `fugu/` runner that wrote them is removed. | [`pfp_data/owe_200.md`](pfp_data/owe_200.md), [`pfp_data/seed_03_operad_all_seven_sectors.yaml`](pfp_data/seed_03_operad_all_seven_sectors.yaml) |
| `plans/` | **Reviewable Migration Plans (`00`–`07`)** — `PROPOSED` architecture, 7-day `v1.0RC` schedules, and source reconciliation reviews awaiting human decision. | [`00_master_pfp_migration_plan.md`](plans/00_master_pfp_migration_plan.md), [`07_oepfp_protocol_core_review_and_plan.md`](plans/07_oepfp_protocol_core_review_and_plan.md) |

---

## 2. Protocol-Core Architectural Summary (`004_oepfp` & `omega_engine_pfp`)

Review of [`education/9_omega_engine_documentation/004_oepfp/`](../../education/9_omega_engine_documentation/004_oepfp/README.md) and `anomalon@98fca6ef5ee7468797c4f3f7a36b639bf0ab1303:omega_engine_pfp/` establishes the shared protocol-envelope design that connects the six pillars above (full reconciliation in [`07_oepfp_protocol_core_review_and_plan.md`](plans/07_oepfp_protocol_core_review_and_plan.md)):

1. **Four-Axis Separation:** `prompt`, `packet`, `stage`, and `mode` are strictly separated axes; a prepared prompt or schema-valid reply is never an accepted mathematical witness.
2. **Eight-Stage Host Pipeline & Bounded Regimes:** Turn orchestration runs across bounded stages (`drive_turn.py`, `execute_stage_pipeline.py`, `abstention_governor.py`) under four declared regimes (`regime_branch_o_observational`, `regime_branch_q_opaque_normalizer`, `regime_branch_u_undecidable`, `regime_fence_only`).
3. **Twelve Typed Packet Schemas:** Canonical wire contracts (`packet_envelope_v2`, `prompt_artifact_v1`, `candidate_artifact_v1`, `evaluation_receipt_v1`, `elimination_receipt_v1`, `coboundary_score_v1`, `code_change_proposal_v1`, `llm_turn_v1`, `kill_condition_refusal_map_v1`, and `rust_prime_host_{description,request,outcome}_v1`) separate untrusted proposals from host verification.
4. **Core-Only Lean Anchors:** [`CarrierOrigin.lean`](../../education/9_omega_engine_documentation/004_oepfp/lean4/CarrierOrigin.lean) (`7` `ProtoSupport` obligations) and [`ThymusScreening.lean`](../../education/9_omega_engine_documentation/004_oepfp/lean4/ThymusScreening.lean) (Lemma C `sound_all_iff` / `self_panel_soundness` proving exact `E = P` correspondence is necessary and sufficient for panel soundness).

---

## 3. Offline Replay Commands (Current Verified Surface)

- **PFP Operads (`v0.0`):**
  - Lean `4.33.0`: `lean experiments/pfp/operads/lean4/PfpOperads.lean`
  - Python `3.12`: `py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v`
  - Rust (`cargo` offline): `cargo test --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml`
- **Combined `pfp_data` records:** The root `fugu/` runner and `fugu/test_verification.py` are removed. The combined records stay in `experiments/pfp/pfp_data/`.
