# Master PFP Migration Plan (`v0.0` -> `v1.0RC`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** The bulk-import ban in this plan was superseded on 2026-12-03 by an explicit deposit of `proposal_fidelity_protocol_pfp` at `d8260ceb4013fd299fda11d4f4e5e809a658fde1`. See [`../IMPORT.md`](../IMPORT.md). Decisions D-01 through D-05 were not taken by that deposit. The six-pillar reconstruction recorded below is the earlier omega_codex work, and it is still in this tree where its paths did not collide.  
**Terms (`holds_on`):** Read-only source provenance pinned below; zero mutations to `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/` without explicit human author consent.

---

## 1. Purpose and Scope

This master plan governs the staged reconstruction and migration of the **Proposal Fidelity Protocol (`proposal_fidelity_protocol_pfp`)** estate and its aligned **Anomalon (`omega_engine_*`)** and **Omega Codex (`education/9_omega_engine_documentation/`)** specifications into [`experiments/pfp/`](../README.md).

Rather than importing ~27,000+ historical files wholesale, every pillar is reconstructed from first principles into a clean, minimal, tri-language (`Lean 4.33.0` + zero-float `Python 3.12` + zero-dependency offline `Rust`) core bound by shared `parity_vectors.json` fixtures, explicit `terms` (`holds_on`), and claim-disciplined papers/ledgers.

That bulk-import limit was later lifted. The deposit recorded in [`../IMPORT.md`](../IMPORT.md) placed the whole tracked source tree in this directory. The reconstruction rules below still apply to new work that claims to be a reconstructed core.

---

## 2. Pinned Authoritative Sources

| Source Repository / Tree | Pinned SHA / Snapshot | Observed Subtrees & File Counts |
|---|---|---|
| `proposal_fidelity_protocol_pfp` | `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` | `workflows/` (13,155 across `wf01`–`wf57`), `pfp/` (5,790), `atlas/` (4,803), `code/` (4,350), `dag/` (3,715), `operads/` (2,113), `ops/` (851), `.agents`/`.claude`/`.codex`/`.grok` (626/577/577/577), `governance/` (368), `eis/` (272), `pciv/` (143), `pfp_lab/` (68), `pfp_core/` (61), `tests/` (53), `csharp/` (35), `lean4/` (20) |
| `anomalon` | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `omega_engine_operads/` (6,119 local / 4,079 tree), `omega_engine_epistemic_immune_system/`, `omega_engine_prompt_civilization/`, `omega_engine_pfp/`, `omega_engine_woland/`, and Rust crates `omega_operad_theory`, `omega_operads`, `omega_operad_canon`, `pfp_operads`, `omega_epistemic_immune_system`, `pfp_immune`, `omega_prompt_civilization` |
| Local Omega Codex Documentation | Checked-in repository tree | [`004_oepfp`](../../../education/9_omega_engine_documentation/004_oepfp/README.md), [`008_oeop`](../../../education/9_omega_engine_documentation/008_oeop/README.md), [`009_oeeis`](../../../education/9_omega_engine_documentation/009_oeeis/README.md), [`010_oepciv`](../../../education/9_omega_engine_documentation/010_oepciv/README.md), [`011_oewoland`](../../../education/9_omega_engine_documentation/011_oewoland/README.md), [`012_oecogops`](../../../education/9_omega_engine_documentation/012_oecogops/README.md), [`013_oegov`](../../../education/9_omega_engine_documentation/013_oegov/README.md), [`019_oeops`](../../../education/9_omega_engine_documentation/019_oeops/README.md) |

---

## 3. Current Baseline (`v0.0` Verified State)

| Pillar Directory | Current Status | Observed Artifacts & Checks |
|---|---|---|
| [`operads/`](../operads/README.md) | **`v0.0` Baseline Complete** | `48` new files; `52` standalone Lean `4.33.0` theorems (`import Init` only, `13` zero-axiom, `18` `[propext]`, `21` `[propext, Quot.sound]`, `0` `sorry` / `Classical.choice` / custom axioms); `20/20` Python tests (`0` floats); `20/20` offline Rust tests + `clippy` clean (`0` external deps, `0` `f32`/`f64`); byte-identical `parity_vectors.json`; synced [`paper.md`](../operads/paper.md) and [`paper_claim_ledger.md`](../operads/paper_claim_ledger.md) (`OP-01`–`OP-24`). |
| [`eis/`](../eis/README.md) | Placeholder only | `README.md` only (`PROPOSED` plan in [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md)). |
| [`pciv/`](../pciv/README.md) | Placeholder only | `README.md` only (`PROPOSED` plan in [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md)). |
| [`actors/`](../actors/README.md) | Placeholder only | `README.md` only (`PROPOSED` plan in [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md)). |
| [`institutions/`](../institutions/README.md) | Placeholder only | `README.md` only (`PROPOSED` plan in [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md)). |
| [`workflows/`](../workflows/README.md) | Placeholder only | `README.md` only (`PROPOSED` plan in [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md)). |

---

## 4. Six-Pillar Architecture and Dependency Topology

```mermaid
flowchart TB
    OP["1. operads/<br/>(C_10, Subcolours, Planar Trees,<br/>Polarized Triad, Resolver, StructureBench)"]
    EIS["2. eis/<br/>(Antibodies, Thymus Negative Selection,<br/>Two-Signal Danger Gate, Full Treg)"]
    ACT["3. actors/<br/>(4-Wing AgentSlice Manifests,<br/>Generic Swarm Runtime, No Lore)"]
    PCIV["4. pciv/<br/>(Lineage DAGs, Candidate Envelopes,<br/>Held-Out Gates, Negative Register)"]
    WF["5. workflows/<br/>(wf01..wf57 Triage, OperadPlan,<br/>8-Letter DDC Tapes, Append-Only Ledgers)"]
    INST["6. institutions/<br/>(Councils, Norms, Review Packets,<br/>Human Promotion Firewall)"]

    OP -->|"ImmuneScreenPort (fail-closed)"| EIS
    OP -->|"AgentSlice & 4-wing bounds"| ACT
    PCIV -->|"PROPOSED-only candidate intake"| OP
    OP -->|"Checked OperadPlan & budgets"| WF
    WF -->|"DeliberationReceipt chains"| INST
    OP -->|"DeliberationReceipt (AuthorityEffect: None)"| INST
```

### Disposition of Shared Upstream Directories (`pfp_core/` and `pfp@7f3eb7d:lean4/`)

| Upstream Artifact (`pfp@7f3eb7d`) | Primary Target Pillar(s) | Migration Role |
|---|---|---|
| `lean4/OperationTreeFold.lean` | `operads/` | Reconcile into `operads/lean4/` Day-2/Day-5 `OperadPlan` fold proofs. |
| `fm/lean/PrimitiveDifference.lean`, `TypedPacketShadow.lean`, `ShadowBoundary.lean`, `FidelityAdequacy.lean` | `workflows/`, `eis/` | Reconcile into `workflows/lean4/` and `eis/lean4/` core-only Lean `4.33.0` slices (avoiding any `Mathlib` or axiom drift). |
| `lean4/FunnelCompressionClosure.lean`, `LiftPatchSemantics.lean`, `TowerZeta.lean`, `SLevel.lean`, `Sweeper.lean`, `RemainingClaimClosure.lean` | `workflows/`, `pciv/` | Audit exact assumptions in `axiom_report.txt` before reconstructing standalone `import Init` counterparts. |
| `pfp_core/operad_pipe.py`, `operad_ledger.py`, `normalize.py` | `operads/`, `workflows/` | Split: tree/normalization contracts stay in `operads/`; append-only ledger/pipeline runner moves to `workflows/`. |
| `pfp_core/immune_host.py`, `immunity.py` | `eis/` | Core input for `eis/` fail-closed `ImmuneScreenPort` and host-gate adapter. |
| `pfp_core/civilization.py`, `caller_feedback.py` | `pciv/` | Core input for `pciv/` lineage and held-out candidate evaluation. |
| `pfp_core/fidelity.py`, `exclusions.py`, `funnel_v1rc.py`, `outer_loop_v1rc.py`, `release_surface_v1rc.py`, `sequential_ablation_v1rc.py`, `workflow_families/` | `workflows/` | Primary blueprint for `workflows/` minimal `v1.0RC` execution loop and `wf01`–`wf57` triage. |

---

## 5. Non-Negotiable Engineering & Epistemic Invariants (All 6 Pillars)

1. **`terms` Discipline:** Every claim and schema uses **`terms`**, `holds_on`, and `supplies_terms` per [`AGENTS.md`](../../../AGENTS.md). Legacy source fields named `admission` are mapped to `Terms` / `TermsFacet` during reconstruction and never promoted into new prose.
2. **Sovereign Non-Authority:** Every receipt, CLI, solver, and paper under `experiments/pfp/` carries `AuthorityEffect: None`. Only explicit human review can promote work into `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/`.
3. **Zero Floats:** All probability thresholds, Treg ratios, somatic decay weights, fitness comparisons, and residual potentials use exact integers or exact rationals (`fractions.Fraction` in Python, `Ratio { num: i64, den: u64 }` in Rust, `Nat`/`Int` in Lean), checked by AST/type tests.
4. **Core-Only Lean `4.33.0` (`import Init`):** Standalone `lean` verification without `Mathlib`, `sorry`, `admit`, `axiom`, or `Classical.choice` where constructive proofs suffice; never run competing `lake build` jobs against active root builds.
5. **Offline Standalone Rust Crates:** Isolated `[workspace]` crates with zero external dependencies, `#![forbid(unsafe_code)]`, `cargo test --offline`, `cargo clippy --offline -- -D warnings`, and cross-language `parity_vectors.json` parity against Python.
6. **Zero Legacy Bulk-Copying:** Every reconstructed module records its pinned source commit, what was changed/repaired relative to legacy code, and explicit `NONCLAIM`s.
7. **Claim Hygiene:** Narrow, scoped, falsifiable wording only, adhering strictly to the global Claim Hygiene Rule (no unhedged hype verbs or overclaims).

---

## 6. Execution Plans Index

1. [`01_operads_v0_to_v1rc_7day_plan.md`](01_operads_v0_to_v1rc_7day_plan.md) — Detailed Day-2 to Day-7 execution plan for `experiments/pfp/operads/` (`OP-18`–`OP-21` -> `v1.0RC`), file-level targets, per-day falsifiers, and non-colliding swarm slice assignments.
2. [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md) — Dedicated `v0.0` -> `v1.0RC` migration plans for `eis/`, `pciv/`, `actors/`, `institutions/`, and `workflows/`, including `wf01`–`wf57` three-tier triage and cross-pillar boundary contracts.

---

## 7. Human Review & Decision Checkpoints (Required Before Execution)

| Decision ID | Question Requiring Human Choice | Options | Default Recommendation |
|---|---|---|---|
| **D-01** | Execution sequencing across the 7-day window | **(A)** Finish `operads/` Day-2..Day-7 to `v1.0RC` first (building thin interface slices in sibling pillars on Days 3–6), then flesh out sibling pillars; **(B)** Run `operads/` Day-2..7 in parallel with `eis/` and `workflows/` `v0.0` kernels. | **(A)** Keeps `operads/` focused on hitting `v1.0RC` cleanly within 7 days without cross-pillar churn. |
| **D-02** | Rust workspace layout under `experiments/pfp/` | **(A)** Keep one isolated Rust crate per pillar (`experiments/pfp/<pillar>/code/rust/`); **(B)** Create a shared `experiments/pfp/code/rust/` Cargo workspace once Day-3 `eis/` begins. | **(B)** for cross-pillar code reuse once `eis/` starts, or **(A)** during `operads/`-only work so `operads/code/rust/` stays self-contained. |
| **D-03** | Scope of `workflows/` (`wf01`–`wf57`, 13,155 files) | **(A)** Reconstruct Tier-A core primitives only (`wf01`, `wf07`, `wf09`, `wf14`, `wf29`, `wf32`, `wf39`, `wf41`, `wf43`, `wf50`, `wf55`–`wf57`) + `pfp_core` loop; **(B)** Catalog all 57 workflows first before selecting v0.0 targets. | **(B) then (A)**: produce a full 57-workflow triage ledger in `workflows/docs/`, then implement only Tier-A in `v0.0`. |
| **D-04** | Placement of `pfp_core/` and `pfp@7f3eb7d:lean4/` proof artifacts | **(A)** Split across `operads/`, `eis/`, `pciv/`, `workflows/` per Section 4 table; **(B)** Keep a shared `experiments/pfp/core/` folder. | **(A)** Matches the requested six-folder taxonomy under `experiments/pfp/`. |
| **D-05** | Day-7 graduation criteria | Confirm whether `v1.0RC` remains strictly inside `experiments/pfp/` until a separate human review PR promotes selected modules/claims into `dag/derivation_dag.json`, `lean4/`, and `code/rust/`. | Stay strictly inside `experiments/pfp/` through Day 7; emit a human sign-off ADR packet only. |

---

## 8. Claim Discipline Summary

1. **What this plan supports:** A source-grounded, dependency-ordered migration roadmap covering all six `experiments/pfp/` pillars and pinned revisions of `proposal_fidelity_protocol_pfp`, `anomalon`, and `education/9_omega_engine_documentation/`.
2. **What it does not support:** Completion of any `OPEN` (`OP-18`–`OP-21`) or sibling-pillar deliverable (`eis/`, `pciv/`, `actors/`, `institutions/`, `workflows/`), nor authorization to start edits without human review.
3. **Narrowest defensible claim:** Organizes the exact pinned source counts, `v0.0` verified baseline, cross-pillar invariants, and five explicit human decisions required prior to executing Day-2 through Day-7 or sibling-pillar migrations.
4. **Next step needed:** Human review and approval of Decisions **D-01** through **D-05** (and any revisions to [`01_operads_v0_to_v1rc_7day_plan.md`](01_operads_v0_to_v1rc_7day_plan.md) or [`02_sibling_pillars_migration_plans.md`](02_sibling_pillars_migration_plans.md)) before launching execution.
