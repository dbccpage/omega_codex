# Omega engine v0 (Python) — stages 0–10

AuthorityEffect: None. Models argue; a host checks. No model verdict counts:
VERIFIED requires a non-synthetic host-selected checker PASS on an explicit
bound verification request (claim id + canonical claim + witness + checker
identity/config) plus host-owned budget accounting; OPEN_OBSTRUCTION
requires a VALID_COUNTEREXAMPLE. The identity checker is synthetic
plumbing only. Runner-asserted verdicts/terminals are refused. Receipt
levels RECEIPT_CONSISTENT / TRANSITION_REPLAYED / CHECKER_REEXECUTED /
UNVERIFIED are distinct; hashes are indexes, not provenance.

Plan: `experiments/008_delusional_idea/0_design_docs/omega_engine_v0_py_plan.md`.
Receipt with per-stage evidence and fences: `STAGES_RECEIPT.md` in this directory.

## Layout

| Stage | Module | What |
| --- | --- | --- |
| 0 | `engine.py`, `../omega_engine_v0.py` | One dry-runnable round; Fake/LlmCall providers |
| 1 | `state.py` | `state.yaml` schema/loader/writer; antibody definitions are text |
| 2 | `stage_graph.py` | Stage graph from YAML; host stages refuse seat/model |
| 3 | `opposition.py` | ≥2 blind opposers; Reject effective only with host-replayed witness |
| 4 | `consolidator.py` | Host validation of proposed next state; typed refusals |
| 5 | `controller.py`, `gate.py` | Round loop, budget, retry 3, terminals, receipt replay |
| 6 | `verifiers.py` | Crucible / exact rational / algebraic / Lean-replay checkers |
| 7 | `archive.py` | 3-slot portfolio, mutagens, 2-round sanctuary |
| 8 | `roster.py`, `examples/roster.yaml` | Roster single source, presets, routing, cost ledger |
| 9 | `ablation.py` | Monolithic vs split, ≥3 seeds/arm, counts from replayed receipts only |
| 10 | `atlas.py`, `gate/` (Rust) | Claim-ledger binding; Rust terminal/disposition gate |

Examples: `examples/state.yaml`, `examples/controller.yaml`, `examples/roster.yaml`.
Tests: `../tests/test_omega_engine_stage*.py`.

## Run

```bash
python -m pytest experiments/nvidia/tests -q          # offline, fake provider
python experiments/nvidia/omega_engine_v0.py --round-dir /tmp/round --dry-run
python experiments/nvidia/omega_engine_v0.py --round-dir /tmp/offline --offline-demo  # deterministic synthetic all-stages
cargo test --manifest-path experiments/nvidia/omega_engine/gate/Cargo.toml
```

Dry-run is the default and sends nothing. Live calls need explicit `--live`
(free models only unless `--allow-paid`). PyYAML is the only non-stdlib
dependency; absence fails closed with a typed refusal.

## Fences

No live model call was made building this. No research result is claimed.
Lean replay is INCONCLUSIVE when no `lean` binary is present. Ablation counts
are fake-provider plumbing unless run live by Jeremy; they do not establish
immune-separation in general. Python/Rust gate agreement is a shared fixture
table, not a proof of equivalence. Hashes index records; they do not prove a
checker ran.
