# Canonical Moscow Operads Derivation DAG (`R2`, `R5`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Machine Artifact:** [`derivation_dag.json`](derivation_dag.json)  
**Schema:** [`dag/v2/schemas/dag_v2.schema.json`](../../../../../dag/v2/schemas/dag_v2.schema.json) (`DagNodeV2`, `EdgeTransitionV2`, `ArtifactLocator`)  
**Canonical Paper Claim Ledger:** [`atlas/papers/008_proposal_fidelity_protocol/operads/paper_claim_ledger.md`](../../../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper_claim_ledger.md)  
**Validator:** [`validate_operad_dag.py`](validate_operad_dag.py)

---

## 1. Purpose and Preservation Boundary

[`derivation_dag.json`](derivation_dag.json) establishes the canonical derivation DAG (`R2`) unifying the consolidated operad and Woland swarm derivations across:
- **Lean 4.33.0 (`import Init` core-only, zero `Classical.choice`, zero `sorryAx`):** [`fm/lean/OmegaEngine/Moscow/Operads/`](../../../../../fm/lean/OmegaEngine/Moscow/Operads/AxiomAudit.lean) and [`experiments/woland_swarm/lean4/WolandSwarmCore.lean`](../../../../woland_swarm/lean4/WolandSwarmCore.lean).
- **Rust (`0` `f32`/`f64`, `#![forbid(unsafe_code)]`):** [`code/rust/omega_engine/moscow/operads/`](../../../../../code/rust/omega_engine/moscow/operads/src/lib.rs), `code/rust/protocol/{operad_canon,operads,pfp_operads}`, `code/rust/math/operad_theory`, `code/rust/runtime/symbol_host_runtime`, and the isolated v0.0 reference oracle [`experiments/pfp/operads/code/rust/`](../../../../pfp/operads/code/rust/Cargo.toml).
- **Python parity and hygiene suites:** [`experiments/pfp/operads/code/`](../../../../pfp/operads/code/pfp_operads/colours.py), [`experiments/woland_swarm/code/`](../../../../woland_swarm/code/woland_swarm/operad_eis_pciv.py).

Root [`dag/derivation_dag.json`](../../../../../dag/derivation_dag.json), `dag/derivations/`, and [`experiments/pfp/dag/derivations_dag.json`](../../../../pfp/dag/derivations_dag.json) remain untouched (`OP-24` promotion firewall).

---

## 2. Buckets, Edge Kinds, and Terms Discipline

| Bucket | Count | Scope & Rule |
|---|---:|---|
| **`DERIVED`** | 29 | Nodes binding verified `lean_decl` declarations (`allowed_axioms` at most `["propext", "Quot.sound"]`) and/or `rust_check` targets on disk, declaring `S0_lean_core_host` in `holds_on` and `defines_terms: []`. |
| **`OWED`** | 10 | Foundational host `Terms` providers (`OWE-OP-00`, `OWE-OP-SYNTAX`, `OWE-OP-POLAR`), closed architectural decisions (`OP-DEC-01`..`06`), and open unfreezing choices (`WOL-DEC-01`). |
| **`IMAGINED`** | 4 | Downstream unverified extension target (`IMG-OP-13B-LEAN`) and permanent `NONCLAIM` boundaries (`IMG-OP-22`, `IMG-OP-23`, `IMG-OP-24`). |
| **Total** | **43** | **124 edges** (`24` `derives`, `91` `supplies_terms`, `3` `extends_to`, `6` `motivates_bridge`). |

Every node declares a non-empty `holds_on` list and a `defines_terms` array (`[]` on `DERIVED` nodes, defined term identifiers on `OWED` and `IMAGINED` providers). Every `OWED` term dependency on another node is witnessed 1:1 by an incoming `supplies_terms` edge.

---

## 3. Claim and Decision Coverage

| Node ID | Claim / Decision ID | Bucket | Status Detail | Primary Witness Modules |
|---|---|---|---|---|
| `OWE-OP-00` | `OP-TERMS-CORE` | `OWED` | `SUPPLIED_HOST_TERMS` | `experiments/anomalon/moscow/operads/README.md` |
| `OWE-OP-SYNTAX` | `OP-TERMS-SYNTAX` | `OWED` | `SUPPLIED_HOST_TERMS` | `experiments/anomalon/moscow/operads/01_architecture_and_three_stratum_spec.md` |
| `OWE-OP-POLAR` | `OP-TERMS-POLAR` | `OWED` | `SUPPLIED_HOST_TERMS` | `experiments/anomalon/moscow/operads/02_woland_swarm_operads_wiring.md` |
| `OWE-OP-DEC-01`..`06` | `OP-DEC-01`..`06` | `OWED` | `SUPPLIED_HOST_TERMS` | `DESIGN.md`, `DECISION_CLOSURE_REGISTER.md`, `protocol/*`, `operad_theory` |
| `OWE-WOL-DEC-01` | `WOL-DEC-01` | `OWED` | `UNFREEZING_CHOICE` | `experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md` |
| `DER-OP-01`..`07`, `09`..`12`, `13A`, `14`, `17`..`19` | `OP-01`..`07`, `09`..`12`, `13a`, `14`, `17`..`19` | `DERIVED` | `LEAN4_AND_RUST_VERIFIED` | `OmegaEngine.Moscow.Operads.{Colours,Planar,Subcolours,Polarized,AxiomAudit}` + Rust |
| `DER-OP-08`, `13B`, `15`, `16`, `20`, `21` | `OP-08`, `OP-13b`, `OP-15`, `OP-16`, `OP-20`, `OP-21` | `DERIVED` | `RUST_VERIFIED` | `pfp_operads`, `omega_moscow_operads`, `omega_operad_canon`, `omega_operads`, `engine_operad_theory`, `engine_symbol_host_runtime` |
| `DER-SW-01`, `DER-SW-02` | `SW-01`, `SW-02` | `DERIVED` | `LEAN4_VERIFIED` | `WolandSwarmCore`, `OmegaEngine.Moscow.Operads.WolandSwarm` |
| `DER-WOL-OP-01`..`03` | `WOL-OP-01`..`03` | `DERIVED` | `LEAN4_AND_RUST_VERIFIED` | `OmegaEngine.Moscow.Operads.WolandSwarm` + `omega_moscow_operads`, `omega_operads` |
| `DER-WOL-OP-04` | `WOL-OP-04` | `DERIVED` | `LEAN4_VERIFIED` | `OmegaEngine.Moscow.Operads.WolandSwarm` + `engine_operad_theory::kernel::reindex` |
| `DER-WOL-OP-05` | `WOL-OP-05` | `DERIVED` | `RUST_VERIFIED` | `omega_moscow_operads::woland_swarm_operad` |
| `IMG-OP-13B-LEAN` | `OP-13B-TARGET` | `IMAGINED` | `PLANNED_STAGE` | `paper_claim_ledger.md` (`OP-13b` Lean extension target) |
| `IMG-OP-22`..`24` | `OP-22`..`24` | `IMAGINED` | `QUARANTINED_CANDIDATE` | `paper.md` §6 (`NONCLAIM` boundaries) |

---

## 4. Validation and Claim Hygiene

Run the standalone validator and pytest suite:

```powershell
py -3.12 experiments/anomalon/moscow/operads/dag/validate_operad_dag.py
py -3.12 -m pytest -q experiments/anomalon/moscow/operads/dag/tests --basetemp=.pytest_tmp_m2
```

1. **What this supports:** Structural acyclicity, `dag_v2.schema.json` conformance, 1:1 `holds_on` <-> `supplies_terms` wiring, on-disk existence and SHA-256 binding of all cited Lean/Rust/Python artifacts, and 1:1 claim parity with `paper_claim_ledger.md`.
2. **What it does not support:** Runtime execution of `lake build` or `cargo test` by the static DAG validator, formal Lean mechanization of `OP-13b` intake, or any claim excluded under `OP-22`..`OP-24`.
3. **Narrowest defensible claim:** Under the declared `Terms`, `derivation_dag.json` records a fail-closed dependency graph over 43 nodes and 124 edges matching the consolidated Moscow operad artifacts on disk.
4. **Next test needed:** Execute the M7 sequential `lake build` and `cargo test` runs across all referenced targets.
