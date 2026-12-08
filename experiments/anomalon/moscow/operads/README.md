# Moscow Operads — Canonical Architecture & Consolidation Index

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Direct inspection of the operad documentation, formal Lean 4 modules, Rust crates, Python packages, and parity vectors across `omega_codex_1` and sibling `C:\Users\a343o\source\repos\anomalon`.
- **`supplies_terms`:** One canonical index unifying the three-stratum operad architecture, Woland swarm operad wiring, cross-repo parity register, and links to the canonical paper in `atlas/papers/008_proposal_fidelity_protocol/operads/`.
- **`Receipt`:** Prose here carries `AuthorityEffect: None` and confers zero execution or promotion authority. Any compliance verdict requires an explicit `Receipt` emitted by checked code, Lean elaboration, or test execution on declared finite inputs.

---

## 1. Canonical Home & Consolidation Map

This directory (`experiments/anomalon/moscow/operads/`) is the **single canonical documentation home** for operads and Woland swarm operads (`R1`). Existing operad specifications, manifests, and formalizations remain preserved in place and are indexed here rather than deleted or bulk-moved (`R5`).

| Artifact / Pillar | Canonical Home | Role & Status |
|---|---|---|
| **Canonical Documentation (`R1`)** | [`experiments/anomalon/moscow/operads/`](README.md) | Master spec, source reconciliation, 3-stratum architecture, Woland wiring, decision/parity register, and `MANIFEST.yaml` |
| **Canonical Operads Paper (`R1`)** | [`atlas/papers/008_proposal_fidelity_protocol/operads/paper.md`](../../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md) | Single canonical paper unifying `OP-01`..`OP-24`, `OP-18` subcolour erasure, `OP-19` 4-polarity core, Woland swarm composition, and negative controls |
| **Canonical Paper Claim Ledger (`R1`)** | [`atlas/papers/008_proposal_fidelity_protocol/operads/paper_claim_ledger.md`](../../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper_claim_ledger.md) | 1:1 claim-to-witness ledger binding claim IDs to Lean, Rust, Python, and falsifiers |
| **Canonical Derivation DAG (`R2`)** | [`experiments/anomalon/moscow/operads/dag/derivation_dag.json`](dag/derivation_dag.json) | Consolidated operad derivation DAG (`43` nodes: `29 DERIVED` / `10 OWED` / `4 IMAGINED`) consistent with root `dag/v2/schemas/dag_v2.schema.json` |
| **Canonical Lean 4 Formalization (`R3`)** | [`fm/lean/OmegaEngine/Moscow/Operads.lean`](../../../../fm/lean/OmegaEngine/Moscow/Operads.lean) | Core-only (`import Init`) Lean `4.33.0` consolidation (`Colours`, `Planar`, `Subcolours`, `Polarized`, `WolandSwarm`, `AxiomAudit`) |
| **Canonical Rust Crate (`R4`)** | [`code/rust/omega_engine/moscow/operads/`](../../../../code/rust/omega_engine/moscow/operads/Cargo.toml) (`omega_moscow_operads`) | Unified Rust crate bridging Stratum 1–3 workspace crates, `OP-18` subcolours, `TermsFacet`, and `WolandSwarmOperad` |

---

## 2. Reading Order

1. [`00_source_map_and_reconciliation.md`](00_source_map_and_reconciliation.md) — Complete cross-repo inventory across `omega_codex_1` (Worlds A & B) and `anomalon` (World C), preserving legacy files in place.
2. [`01_architecture_and_three_stratum_spec.md`](01_architecture_and_three_stratum_spec.md) — Three-stratum colour/operation typing ($\mathcal{C}_{10}$ + `DdcOp` + `OP-18` subcolours + `TermsFacet`, 5-tier `engine_operad_theory` + estate `kernel/*` + `OperationalWorkflowQuotient`, and `PromptColour`/`OperadTree`/`pfp_operads` 48 families).
3. [`02_woland_swarm_operads_wiring.md`](02_woland_swarm_operads_wiring.md) — End-to-end Woland swarm operad wiring: 5-seat blind protocol, 7-stage perimeter, 22 primary gates, `TypedWolandOperad`, `RunNativeStagedPfpUseCase`, `ExplicitInputAction`, `GateIdeal`, 3-state `BudgetLedger`, `TwoSignalDangerGate`, and `SYMBOL_GAME_PROTOCOL_V2`.
4. [`03_cross_repo_parity_and_decisions.md`](03_cross_repo_parity_and_decisions.md) — Decision and defect matrix (`OP-01`..`OP-24`, `OP-DEC-01`..`06`, `OBS-03`..`06`, `OBS-10`, `W-02`/`W-03`) and all six mandatory negative/null controls.
5. [`MANIFEST.yaml`](MANIFEST.yaml) — Machine-readable inventory of canonical docs, preserved upstream sources, cross-milestone targets, and offline check commands.

---

## 3. Terminology & Authority Invariants (`R5`)

- Every newly authored or updated specification, schema, Lean module, Rust crate, Python module, and skill uses **`Terms`**, **`holds_on`**, **`supplies_terms`**, and **`Receipt`**.
- All operad operations, resolvers, compilers, and receipts enforce **`AuthorityEffect: None`** and **`authorized_by: None`**. Human promotion authority stays outside the operadic machine.
- Exact integer and rational arithmetic (`int`, `fractions.Fraction`, `i64`/`u64`, `BigInt`/`BigRational`, cleared integer denominators) is required on all gating, residual, Treg, and somatic-decay paths; floating-point (`float`/`f32`/`f64`) arithmetic is excluded.

---

## 4. Claim Hygiene Summary

1. **What this index supports:** A source-grounded navigation and architectural map linking all existing operad documentation, designs, Lean models, Rust crates, Python packages, and Paper 008 into one canonical root at `experiments/anomalon/moscow/operads/`.
2. **What it does not support:** Runtime execution claims beyond the executed suites recorded in verification receipts, live LLM delivery improvements, or promotion into root `dag/derivation_dag.json` (`AuthorityEffect: None`).
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, this directory establishes the canonical documentation index and cross-repo specification boundary while leaving all pre-existing manifests, frozen snapshots (`code/rust/anomalon/`), and author-review deposits (`atlas/papers/008_proposal_fidelity_protocol/pfp/publication/`) untouched in place.
4. **Next test needed:** Run `py -3.12 -m pytest -q experiments/anomalon/moscow/operads/tests atlas/papers/008_proposal_fidelity_protocol/operads/tests --basetemp=.pytest_tmp_m1a` to verify all M1a docs, links, manifest fields, and terminology checks.
