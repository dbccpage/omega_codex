# Stages receipt — omega engine v0 (Python), Step 0 + stages 1–10

AuthorityEffect: None. Base: main `912860b380b7874d1d32e4fecc68f3c711390788`
(re-pinned live 2026-12-24; open PRs #1584/#1590/#1592/#1593 checked, none
touches `experiments/nvidia/**`). No live model call was made. No research
result is claimed. Merge is Jeremy's.

## Sources read (grounding, not provenance invention)

- Plan: `experiments/008_delusional_idea/0_design_docs/omega_engine_v0_py_plan.md` (full).
- `experiments/nvidia/llm_call.py` (REGISTRY tuples; `call(entry,prompt,system,
  max_tokens,effort,env,timeout)`; empty content raises; paid = cost_class != free).
- `experiments/008_delusional_idea/round_005/crucible_test.py` (`evaluate`,
  `extract`, `check_yaml`, CLI), `stage1_generator.md`, `stage3_critic.md`,
  `crucible_005.md`.
- `omega_engine_pfp/infrastructure/yaml/stages/controller.yaml` (stage shape;
  note its host stages 5 and 8 carry `seat` fields — this loader refuses
  seat/model on host stages by design, so that file as-is is refused here).
- `omega_engine_woland/the_master_and_margarita/retinue_presets.yaml`
  (preset shape only; seat→model mapping here follows the plan roster).
- `src/omega_engine_v0/roles/02-opposer.md` (numbered Keep/Reject) and
  `05-woland.md` (disposition close).
- `atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md` (Claim ID table shape).
- `omega_engine_pfp/tests/test_stage_dependency_graph.py` located; stage-2
  graph test is analogous in intent, written against this loader.

## What was built, per stage

| # | Module(s) | Check (test file, count) |
| --- | --- | --- |
| 0 | `engine.py`, `../omega_engine_v0.py` | `test_omega_engine_stage00_engine.py` (6): fake round end-to-end, broken next-YAML refusal terminal, paid refused pre-call, unknown-model refused, constructor antibody-leak absence + leak refusal |
| 1 | `state.py`, `examples/state.yaml` | `stage01` (7): round-trip identity, bare `AB999` fails, bare-ID definition fails, bool≠int, unknown key/duplicate/budget, ill-formed controls |
| 2 | `stage_graph.py`, `examples/controller.yaml` | `stage02` (6): topo order, missing dependency refused, model/seat on host refused, seat/handler requirements, cycle/duplicate, controller.yaml int-id shape |
| 3 | `opposition.py` | `stage03` (8): assertion-only Reject has zero effect, false witness no effect, true witness obstructs, ≥2 opposers, blind-view absences/cap, adversarial witness AST, DISPOSITION parse |
| 4 | `consolidator.py` | `stage04` (4): valid fenced/raw, antibody cap, duplicate dead end/operon, budget monotone, 300-case seeded fuzz → valid or typed refusal from declared code set, zero unhandled |
| 5 | `controller.py`, `gate.py` | `stage05` (8): gate fixtures, VERIFIED only host PASS, stall K, budget exhaustion STALLED never VERIFIED, replay identity, tamper + fabricated-PASS refusal, retry limit 3 |
| 6 | `verifiers.py` | `stage06` (5): rational identity pos/near-miss/malformed, algebraic pos/neg/square-d/float, crucible missing→INCONCLUSIVE + bad→FAIL, Lean absent→INCONCLUSIVE + sorry/axiom→FAIL, registry |
| 7 | `archive.py` | `stage07` (3): 3-slot portfolio rules, mutagen kinds, sanctuary: seeded failing idea survives rounds 1–2, judged round 3 |
| 8 | `roster.py`, `examples/roster.yaml` | `stage08` (8): all 20 plan rows, default preset + family rule, GLM 1024 short-seat refusal, paid refused pre-call, rate-limit backoff [1,2] then success, empty-content fallback + exact ledger, all-fail typed refusal, same-family preset refused |
| 9 | `ablation.py` | `stage09_10` (2 of 4): fake-provider table with counts + fence, <3 seeds / model-set mismatch refused |
| 10 | `atlas.py`, `gate/` Rust crate | `stage09_10` (2 of 4): ledger bind + card check, unknown claim + tampered card refused; `cargo test` 4 passed incl. shared fixture table |

## Verification run at delivery (local mirror of repo paths)

- `python -m pytest experiments/nvidia/tests -q` → **59 passed**
  (crucible/llm_call supplied from main `912860b3` copies via env override,
  since the local mirror contains only new files; in-repo they resolve by
  relative path).
- Existing round_005 suite (fetched from main, run locally unchanged):
  `python -m pytest experiments/008_delusional_idea/round_005/tests -q`
  → **16 passed**.
- CLI `--dry-run` on round_005 stage1/stage3 prompts with example state:
  prints 3 assembled prompts, sends nothing; constructor prompt contains no
  antibody definition text (checked mechanically).
- `cargo test` in `omega_engine/gate` → **4 passed**, 0 failed
  (cargo 1.85.0, `--offline`, no dependencies).

## Adversarial probes covered by tests

Fabricated PASS terminal in receipts (re-chained hashes) refused on replay
recomputation; mutated checked-operon count breaks hash chain; `True` vs `1`
in state budget/round refused; bare AB reference refused; host-stage model
assignment refused; assertion-only Reject zero effect; sanctuary boundary
rounds 1/2/3; paid model without allow_paid refused before any call;
witness evaluator refuses calls/attrs/subscripts/floats/huge exponents.

## Fences — what this does not establish

- No live model call; debate/model quality and any research claim: NOT_RUN.
- Lean verifier: `lean` absent in the build environment → INCONCLUSIVE path
  tested; a real Lean replay PASS is NOT_RUN.
- Ablation: fake-provider plumbing only; counts do not establish
  immune-separation in general.
- Python/Rust gate agreement is a shared 9-case fixture table, not a proof
  of equivalence.
- Roster rows absent from `llm_call.REGISTRY` (e.g. `prime-intellect/
  intellect-4:free`, `qwen/qwen4-35b-a3b`, `tencent/hy4.1-flash` vs registry
  `hy4-flash`) refuse as unknown_model at the live provider until the
  registry or provider layer is extended — roster is the single source,
  the gap is fenced, not papered over.
- `cost_units` are exact int accounting units (free=0, paid=1/call), not prices.
- Hashes index receipts/files; they do not prove a checker ran. Controller
  verdicts are runner-supplied host inputs; wiring runner→stage-6 verifiers
  for a live crucible is the caller's step.
- PyYAML is the only non-stdlib dependency; absent PyYAML fails closed.
