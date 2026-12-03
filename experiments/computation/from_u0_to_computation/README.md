# From U0 to Computation: Types, Rewriting, Complexity, Irreducibility, and Quantum Information

Second computation research paper workspace under `experiments/computation/`, folding the three prior computation essays verbatim into `sources/`, tracing the full Omega Codex road from `U0` (`DER-01` / `<>`) through types, rewriting, `TM0`, halting, authorization, complexity, multiway causal invariance, computational irreducibility, Algorithmic Information Theory, `SKI`/reversible gates, and finite quantum information, and auditing the entire computation corpus against eight standard domains of computation.

> **Epistemic boundary:** **`OWE-51` (`COMP-P-VERSUS-NP-OPEN`) remains `OPEN`.** Nothing in this package resolves $\mathsf{P}$ versus $\mathsf{NP}$ for deterministic Turing machines. Every derived result holds strictly on its declared finite, constructive, or external host terms, and October–November 2026 ETH reports remain strictly `REPORTED / UNCHECKED`.

## What This Experiment Asks

1. How far does Omega Codex's registered derivation corpus (`dag/derivation_dag.json` and `dag/derivations/`) carry the constructive road from primitive difference `U0` (`DER-01`) to `OmegaOne`, `UCode`/`WCodeSuccession`, `TM0` rewriting, authorization boundaries, `StandardTapeClasses`, `witnessed_difference_erasure` (`DER-44977`–`DER-44992`), `BookedPhase`/`CheapPhases`, and `FaultToleranceRecurrences`?
2. Which standard computation topics remain unmechanized, `IMPORTED`, `OPEN`, or `MISSING` across an eight-domain completeness audit (Foundations; Automata & Circuits; Complexity Theory; Irreducibility, CA & Multiway; Algorithmic Information Theory; Quantum Computation; Thermodynamic & Reversible Computation; Interactive, Probabilistic & Distributed Computation)?
3. Can the core-only Lean 4.33.0 (`[propext, Quot.sound]`, zero `Classical.choice`, zero Mathlib) boundary be extended with self-contained bridges for multiway causal invariance, clocked time hierarchy and Rule-90 shortcuts vs Rule-110/30 non-additivity, prefix-free Algorithmic Information Theory, `SKI` combinators and finite $2^k$ Landauer erasure, exact $\mathbb{Z}[i]$ / $\mathbb{Z}[\zeta_8]$ quantum circuits and cyclotomic `QFT`, constructive Aaronson–Wigderson algebrization query evasion, and finite boundary pushforward `(q_* w)(b)` over `CommAddMonoid` (`Bool`, `Nat`, `Int`, `GI = ℤ[i]`, kept distinct from order-preserving `pathListPushforward`), paired with deterministic zero-float Python verification replays?
4. Is any publicly available 2026 Perplexity AI `P = NP` artifact or Oct–Nov 2026 ETH preprint germane to `OWE-51` or Omega Codex's computation DAG nodes?
5. How do the stale file paths, toolchain citations (`v4.35.0` vs `v4.33.0`), and lagging ledger statuses in the three prior essays reconcile against `origin/main` (`d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640`), and what did Milestone M1's safety-gated worktree/branch cleanup remove and preserve?

The signed crossing in §4.9 follows the two integer contributions from local tables to a scalar, then compares the cost of executing their contraction trees. [Worked example](paper.md#49-signed-tensor-reframing) · [Claim card](../../../dag/derivations/29_computation/der_signed_tensor_crossing_note.md)

## Package Layout

- [`paper.md`](paper.md) — Main manuscript (`v0.10`) tracing the 7-rung road from `U0` to computation, synchronized `DER-44977`–`DER-44992` review integration (§3.2), `CommAddMonoid` finite boundary pushforward `(q_* w)(b)` vs ordered `pathListPushforward` (§4.8), the 8-domain Completeness Audit, the `2026-11-23` Perplexity P=NP receipt & `2026-11-24` live `pequalnp.com` / external Lean 4 radar companion receipt, stale-reference reconciliation, and 4-part Claim Hygiene Summary + References.
- [`paper_claim_ledger.md`](paper_claim_ledger.md) — Claim-to-evidence ledger (`U0C-01`–`U0C-41`) binding every claim to epistemic status, DAG nodes, Lean 4.33.0 / Python witnesses, and axiom footprints.
- [`paper_change_log.md`](paper_change_log.md) — Reverse-chronological revision and provenance log (`v0.1`–`v0.10`).
- [`atlas/external_lean_sources.md`](../../../atlas/external_lean_sources.md) — Living catalog of verified external Lean 4 and Rust repositories, SPDX licenses, and Track A / Track B intake mappings for `OWE-51` and the wider DAG.
- [`../docs/SHA256_MANIFEST.json`](../docs/SHA256_MANIFEST.json) & [`../docs/ADDENDUM_SHA256_MANIFEST.json`](../docs/ADDENDUM_SHA256_MANIFEST.json) — Verbatim SHA-256 provenance manifests for the three preserved essays, historical [`../docs/perplexity_p_np_2026_11_23_receipt.md`](../docs/perplexity_p_np_2026_11_23_receipt.md), and the companion [`../docs/pequalnp_and_external_lean_2026_11_24_receipt.md`](../docs/pequalnp_and_external_lean_2026_11_24_receipt.md).
- [`lean4/FromU0ToComputation.lean`](lean4/FromU0ToComputation.lean) — Lean 4.33.0 root library importing the eight core modules (`MultiwayCausalInvariance`, `IrreducibilityAndHierarchy`, `AlgorithmicComplexity`, `CombinatorAndReversibleBasis`, `QuantumCircuitBridge`, `AlgebrizationQueryEvasion`, `CyclotomicQFT`, `BoundaryProjectionBridge`).
- [`../code/tests/test_computation_road.py`](../code/tests/test_computation_road.py) — Zero-float exact `unittest` / AST / Claim-Hygiene / source-manifest / double-run determinism suite covering all six Python workers in `code/`.
- [`../docs/evidence/lean_axiom_audit.json`](../docs/evidence/lean_axiom_audit.json) — Programmatic `#print axioms` audit across all `387` public theorems (`92` zero-axiom `[]`, all within `[propext, Quot.sound]`).
- [`../docs/evidence/python_suite_receipt.json`](../docs/evidence/python_suite_receipt.json) — Deterministic Python suite receipt (`14/14` `unittest` cases, `6/6` double-run byte-identical, `0` AST/hygiene/terms violations).
- [`../docs/evidence/dag_computation_census.json`](../docs/evidence/dag_computation_census.json) — Live DAG and Lean receipt census (`4,802` nodes, `11,231` edges, `68` Layer 9 nodes, `87` registered core computation/quantum modules / `2,461` receipt-checked theorems).
- [`../docs/evidence/cleanup_ledger.md`](../docs/evidence/cleanup_ledger.md) — Safety-gated M1 worktree and branch cleanup ledger (`14` removed, `3` pruned/verified absent, `8` preserved, `171` local and `7` remote branches deleted).
- [`../docs/packets/owe_51_packet.json`](../docs/packets/owe_51_packet.json), [`../docs/packets/from_u0_to_computation_packet.json`](../docs/packets/from_u0_to_computation_packet.json) — 3,000-token Atlas selection packets generated via `omega_memory.py build-packet`.

## Where the Findings Landed

This package serves as a synthesis, audit, and standalone formal/executable bridge workspace (`experiments/README.md` links here; companion root slices `DER-44990`–`DER-44992` including `Computation.BoundaryProjectionBridge` are registered in `dag/derivation_dag.json` while `OWE-51` and `OWE-4264` stay `OPEN`):

| Artifact Group | Scope & Counts | Verification / Provenance |
|---|---|---|
| Registered root computation & quantum corpus (`dag/derivation_dag.json`) | `87` core modules (`2,461` receipt-checked theorems: `34` `29_computation` / `1,548` including `16` [`witnessed_difference_erasure`](../witnessed_difference_erasure/README.md) modules / `744` receipt [`470` public]; `25` `08_spine` comp / `254`; `4` other comp / `175`; `19` `BookedPhase` / `405`; `5` `CheapPhases` / `79`) + `3` `ExternalHosts` modules (`26` theorems, `22` `Classical.choice`) + `6` unregistered `fm/lean/math/Computation/*.lean` files | [`../docs/evidence/dag_computation_census.json`](../docs/evidence/dag_computation_census.json), [`dag/derivations/29_computation/README.md`](../../../dag/derivations/29_computation/README.md), [`dag/derivations/08_spine/obligation_derivations/computation.md`](../../../dag/derivations/08_spine/obligation_derivations/computation.md) |
| M2+v0.9 Lean 4.33.0 `FromU0ToComputation.*` (`8` modules) | `387` public theorems (`92` zero-axiom `[]`, `103` `["propext"]`, `3` `["Quot.sound"]`, `189` `["Quot.sound", "propext"]`; zero `Classical.choice`, zero `sorryAx`, zero Mathlib) | [`../docs/evidence/lean_axiom_audit.json`](../docs/evidence/lean_axiom_audit.json) (`all_clean: true`, `NC1`/`NC2` pass) |
| M3 deterministic zero-float Python suite (`6` workers + `test_computation_road.py`) | `multiway_causal_check` (including `boundary_projection_bridge`), `ca_shortcut_and_hierarchy`, `prefix_complexity_census`, `toffoli_and_ski_check`, `exact_qi_circuit_replay`, `dag_computation_census` | [`../docs/evidence/python_suite_receipt.json`](../docs/evidence/python_suite_receipt.json) (`14/14` `unittest` pass, `6/6` double-run byte-identical, `0` float/AST violations) |
| M1 cleanup & Perplexity `2026-11-23` dossier | M1 safety-gated cleanup ledger + `Q1`–`Q15` external search receipt (`pequalnp.com`, Oct 2026 ETH `REPORTED / UNCHECKED`) | [`../docs/evidence/cleanup_ledger.md`](../docs/evidence/cleanup_ledger.md), [`../docs/perplexity_p_np_2026_11_23_receipt.md`](../docs/perplexity_p_np_2026_11_23_receipt.md) |

## How to Reproduce Every Check

Run from the repository root (`from_u0_to_computation`):

```pwsh
# 1. Build all 8 Lean 4.33.0 core modules in this package
lake -d experiments/computation/from_u0_to_computation/lean4 build

# 2. Replay with standard and optimized Python
# The receipt uses the original package-relative names for its 12 audited sources.
py -3.12 experiments/computation/code/tests/test_computation_road.py --check
py -3.12 -O experiments/computation/code/tests/test_computation_road.py --check
py -3.12 -m unittest discover -s experiments/computation/code/tests -p "test_computation_road_suite.py"

# Print the live census with current source paths. The archived v1 receipt keeps its recorded paths.
py -3.12 experiments/computation/code/dag_computation_census.py --stdout

# 3. Verify each of the 6 worker scripts independently in check mode
py -3.12 experiments/computation/code/multiway_causal_check.py --check
py -3.12 experiments/computation/code/ca_shortcut_and_hierarchy.py --check
py -3.12 experiments/computation/code/prefix_complexity_census.py --check
py -3.12 experiments/computation/code/toffoli_and_ski_check.py --check
py -3.12 experiments/computation/code/exact_qi_circuit_replay.py --check
py -3.12 experiments/computation/code/dag_computation_census.py --check
```
