# Stages receipt — omega engine v0 (Python), Step 0 + stages 1–10

## CURRENT-STATE ACCEPTANCE RECEIPT (2026-12-24, supersedes all below)

AuthorityEffect: None. Reviewed head `c17cdae9`; this repair on the same
branch, `experiments/nvidia/**` only. No live or paid call; no new stage,
feature, agent, or model family. Merge is Jeremy's.

Independent fields everywhere a terminal was overloaded:
`mathematical_status` / `execution_origin` (SYNTHETIC default) /
`replay_level` / `research_status=NOT_ESTABLISHED` /
`authority_effect=None`. A synthetic VERIFIED terminal never implies
live research. Typed outcomes: IDENTITY_PROVED / IDENTITY_REFUTED /
COUNTEREXAMPLE_CHECKED / INSTANCE_CHECKED / INSTANCE_REFUTED /
CLAIM_CHECKED / SYNTHETIC_ASSERTION / UNSUPPORTED / INCONCLUSIVE;
OPEN_OBSTRUCTION only on typed refutation.

| ID | Finding (reproduced at c17cdae9 unless noted) | Status |
| --- | --- | --- |
| 3.1/R07 | No independent status fields; synthetic could read as research | FIXED — fields on result/controller/replay/ablation/atlas/engine receipts |
| 3.2/R01 | `x/x==1` already INCONCLUSIVE (refuted as unrestricted PASS) but semantics implicit, class wrong | FIXED — explicit POLY_SEMANTICS (domain Q^n, grammar, total definedness, exact normalization); rational functions UNSUPPORTED |
| 3.2/R02 | Polynomial identity sound but unlabelled | FIXED — IDENTITY_PROVED, semantics in checker config |
| 3.3/R03 | False identity = VALID_COUNTEREXAMPLE with no assignment | FIXED — IDENTITY_REFUTED, no assignment claimed |
| 3.3/R04 | One binding PASS read as universal (`x*x==x` at x=1) | FIXED — instance scope explicit, universal UNSUPPORTED, undefined INCONCLUSIVE, false binding COUNTEREXAMPLE_CHECKED |
| 3.4/R05 | Lean `def P:=True; theorem foo:P` PASSed textual match | FIXED — elaboration-changing commands refused; elaborated `#check` type vs host expected type (separate host run) |
| 3.4/R06 | No toolchain expectation | FIXED — expected 4.35.0 = repo root `lean-toolchain` pin (verified; no 4.33.0 pin in tree), mismatch INCONCLUSIVE; axiom policy + source-size/timeout limits in config |
| 3.5/R08 | Arms could declare different problems; no manifest | FIXED — immutable ArmConfig, manifest hashes (experiment/problem/initial-state/checker/model/prompt/seed/budgets/origin), equivalent problems enforced, declared=executed header check, synthetic `empirical_claim=False` |
| 3.5/R09 | Checker config mismatch | FIXED — manifest mismatch refused; replay mismatch UNVERIFIED |
| 3.6/R12 | Fake/live paths diverged | FIXED — ControlledProvider shared validation; implemented ≠ integrated ≠ validated live recorded |
| P1 | Consolidator could drop operons/antibodies/dead ends/sanctuary | FIXED — VERIFIED_RECORD_DISCARDED / DEAD_END_DISCARDED |
| P1 | Opposition CLAIM_ID assertion alone could obstruct | FIXED — intended statement required for rational obstruction |
| P1/R10 | State identity order-sensitive | FIXED — canonical_state_dict/state_identity; round-trip identity |
| P1/R11 | Atlas verified binding ignored failed verdict | FIXED — failed/inconclusive outcome never promotes |
| P1 | Stage order parsed, not executed | FIXED — execute_stage_graph enforces requires + handlers |
| P1 | Gate finite domain | CHECKED — already exhaustive Python+Rust (64 combos + invalid), no change |
| P1 | Roster vs provider, archive invariants, controller host terminals | CHECKED — existing refusals verified by suite, no defect reproduced |

Verification (exact): `pytest experiments/nvidia/tests -q` → **93 passed**
(81 baseline + 12 R01–R12); `pytest
experiments/008_delusional_idea/round_005/tests -q` → **16 passed**;
`cargo test --offline --manifest-path
experiments/nvidia/omega_engine/gate/Cargo.toml` → **5 passed**;
`git diff --check` clean; offline demo
`omega_engine_v0.py --offline-demo` → VERIFIED terminal,
execution_origin SYNTHETIC, research_status NOT_ESTABLISHED.
Real Lean v4.35.0 exercised in R05/R06. CI as observed on PR, not claimed.

Does not establish: live research, immune-separation, new mathematics,
epistemic correctness, or that any original run happened as recorded.

---

## HISTORICAL RECEIPTS BELOW — SUPERSEDED, preserved verbatim

Everything below is earlier generations (59-test delivery, preliminary
repair, sections 01–15 repair incl. 9-case gate fixtures) kept as
historical evidence. Counts/claims below are not current state.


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
| 5 | `controller.py`, `gate.py` | `stage05` (10): gate fixtures, VERIFIED only host-verifier PASS (controller runs host `verify` on runner `verifier_input`), stall K, budget exhaustion STALLED never VERIFIED, replay identity, tamper + fabricated-PASS refusal, fabricated/mismatched runner verdict + unauthenticated effective-reject refusal, replay VERIFIED-without-host-round refusal, retry limit 3 |
| 6 | `verifiers.py` | `stage06` (6): rational identity pos/near-miss/malformed, algebraic pos/neg/square-d/float, crucible missing→INCONCLUSIVE + bad→FAIL, Lean absent/missing-binary→INCONCLUSIVE + sorry/axiom→FAIL, stub-lean PASS/FAIL/sorryAx-output→FAIL (fixture plumbing), registry |
| 7 | `archive.py` | `stage07` (3): 3-slot portfolio rules, mutagen kinds, sanctuary: seeded failing idea survives rounds 1–2, judged round 3 |
| 8 | `roster.py`, `examples/roster.yaml` | `stage08` (8): all 20 plan rows, default preset + family rule, GLM 1024 short-seat refusal, paid refused pre-call, rate-limit backoff [1,2] then success, empty-content fallback + exact ledger, all-fail typed refusal, same-family preset refused |
| 9 | `ablation.py` | `stage09_10` (4 of 6): fake-provider table counted from replayed controller receipts + fence, fabricated terminal string / claimed-vs-replayed mismatch refused, duplicate arm name refused, <3 seeds / model-set mismatch refused |
| 10 | `atlas.py`, `gate/` Rust crate | `stage09_10` (2 of 6): ledger bind + card check with terminal labelled receipt-asserted/unverified and hash index-only, unknown claim + tampered/label-stripped card refused; `cargo test` 4 passed incl. shared fixture table |
| e2e | all of the above | `test_omega_engine_e2e_review_repair.py` (2): fake-provider state load → round → host-verifier controller → receipt replay → ablation over receipts → atlas bind/check; fabricated verdict/terminal refusals, false claim does not verify |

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

## Review-repair run (2026-12-24, preliminary-review findings 1–6)

Each finding was reproduced against head `18aed5b9` before fixing
(fabricated PASS → VERIFIED; fabricated ablation VERIFIED counted;
duplicate arm names overwrote one row; atlas card presented a fabricated
VERIFIED terminal unlabelled; missing lean binary raised instead of
failing closed; stub lean printing sorryAx with exit 0 → PASS).

- `pytest experiments/nvidia/tests -q` (pytest 9.2.0, in-repo paths)
  → **66 passed** (59 baseline + 7 review-repair controls).
- `cargo test --offline` in `omega_engine/gate` → **4 passed**.
- Real Lean replay (separate scope from the stub fixture): Lean v4.35.0
  `LeanReplayVerifier` on a clean file with `#print axioms` → PASS
  ("does not depend on any axioms"); on `1 = 2 := by decide` → FAIL exit 1.
  This establishes the verifier plumbing against a real binary on those
  two files, not any research claim.

## Adversarial probes covered by tests

Fabricated PASS terminal in receipts (re-chained hashes) refused on replay
recomputation; mutated checked-operon count breaks hash chain; `True` vs `1`
in state budget/round refused; bare AB reference refused; host-stage model
assignment refused; assertion-only Reject zero effect; sanctuary boundary
rounds 1/2/3; paid model without allow_paid refused before any call;
witness evaluator refuses calls/attrs/subscripts/floats/huge exponents.

## Fences — what this does not establish

- No live model call; debate/model quality and any research claim: NOT_RUN.
- Lean verifier: stub-lean tests are fixture plumbing; the real-binary
  replay above covers two small files only.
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
  verdicts are produced by the host-supplied `verify` callable running in
  the controller on the runner's payload; whether that callable is a sound
  checker for a live crucible remains the caller's binding. Receipt replay
  and ablation counting establish consistency + recorded host-verifier
  rounds, not that the original run happened as recorded. Atlas terminals
  are receipt-asserted and unverified.
- PyYAML is the only non-stdlib dependency; absent PyYAML fails closed.

## Sections 01–15 review repair (2026-12-24, head `0d6dfe6c` → this repair)

Each defect below was reproduced at `0d6dfe6c` before fixing (identity
PASS → VERIFIED; unrelated true witness → OPEN_OBSTRUCTION; fabricated
self-consistent receipt replayed VERIFIED; empty/comment/unrelated Lean
PASS under stub exit 0; same receipt counted for all 6 ablation runs;
zero runner-reported calls under budget 1 → VERIFIED; short-seat fallback
took constructor; cross-collection duplicate id / future sanctuary /
unknown mutagen / empty portfolio accepted). FIXED only where a regression
test now covers it. No live model call; no immune-separation, new-math,
or epistemic-correctness claim.

| § | Finding | Correction (files) | Regression test | Status |
|---|---|---|---|---|
| 01 | Identity verifier authorized VERIFIED | `IdentityChecker` synthetic-labelled, controller downgrades synthetic PASS to DIAGNOSTIC_ONLY; explicit `VerificationRequest`/`VerificationResult` bound to claim+witness+checker identity/config; host-selected checker only (`verifiers.py`, `controller.py`) | stage05 identity + fabricated-verdict tests; sections 01/02 | FIXED |
| 02 | Witness/claim substitution | Canonical claim form, stable claim_id; rational/algebraic witness must match claim statement/element/bindings exactly; true-unrelated-for-false-target = INVALID_WITNESS | sections 01/02 | FIXED |
| 03 | Replay levels conflated | RECEIPT_CONSISTENT / TRANSITION_REPLAYED / CHECKER_REEXECUTED / UNVERIFIED distinct; fabricated re-chained receipt at most TRANSITION_REPLAYED, checker reexecution exposes UNVERIFIED; hashes indexes not provenance | stage05 replay-level + fabricated-receipt tests | FIXED |
| 04 | Lean PASS on empty/unrelated, no audit | Host declaration+statement spec, exact correspondence, one declaration, no sorry/admit/axiom/#eval/unapproved imports, scrubbed-env tempdir, host-appended `#print axioms`, sorryAx/unapproved axioms FAIL, missing binary/audit INCONCLUSIVE, toolchain recorded; stub exit-0 is plumbing only | stage06 stub contract; sections real-Lean v4.35.0 | FIXED (isolation is subprocess+tempdir, not a sandbox proof) |
| 05 | Rejection classes conflated | ASSERTION_ONLY / MALFORMED_WITNESS / INVALID_WITNESS / CHECKER_FAILURE / VALID_COUNTEREXAMPLE; only last obstructs (`opposition.py`, controller) | sections 05; stage03 | FIXED |
| 06 | Ablation reuse/unpaired/unbound | Paired seed sets, identical budgets/models/crucible+checker versions, prompt config hashed, receipt bound arm/seed/config/run_id, duplicate run id + receipt-content reuse refused, VERIFIED counts only CHECKER_REEXECUTED, synthetic/unverified/incomplete reported separately | stage09_10 ablation tests | FIXED |
| 07 | Runner-reported budget | Host `BudgetAccountant` pre-call reservation incl. retries/fallbacks/failures; insufficient refused before invocation; paid refused pre-call; cost units labelled accounting units not currency; token budget separate | stage05 retry/budget; sections 07/09 | FIXED |
| 08 | Atlas id-only binding | Canonical claim binding + ledger revision, ledger status recorded unchanged (no promotion), AuthorityEffect None, ledger never modified, legit id + unrelated witness = no verified binding | stage09_10 atlas tests | FIXED |
| 09 | Roster availability/fallback | One authoritative roster config; availability explicit (unknown labelled, unavailable refused), ambiguous ids refused, fallback respects seat/paid/availability, strict row validation | sections 07/09, stage08 | FIXED |
| 10 | No all-stages entry point | `run_offline_pipeline` + CLI `--offline-demo`: state, graph, ingestion, opposition, consolidator, independent checking, controller, budget, receipt, checker-reexecuted replay, ablation, atlas; synthetic labelled, no asserted verdicts; executed/skipped documented in receipt | e2e offline pipeline (deterministic, run twice identical) | FIXED |
| 11 | Gate fixture-only agreement | Exhaustive 64-combination domain (terminal+reason+disposition) separately in Python and Rust; contradictory combos included; invalid Python inputs typed-refused, Rust invalid unrepresentable; not program equivalence | stage05 exhaustive; cargo exhaustive test | FIXED |
| 12 | State/archive hardening gaps | Cross-collection duplicate ids, sanctuary round bounds, unknown/duplicate mutagens (single owner in `state.py`), exact portfolio/budget/subitem fields, bool-as-int, size bounds, duplicate YAML keys refused, transition custody (antibody/operon/sanctuary redefinition, budget maxima monotone), typed refusals | sections 12; stage01/04/07 | FIXED |
| 14 | Mandatory verification | See run below | — | CHECKED |
| 15 | Receipt/PR description | This section; PR description regenerated against final head | — | CHECKED |

### Verification run for this repair

- `pytest experiments/nvidia/tests -q` → **81 passed** (66 baseline at
  `0d6dfe6c`; identity-verifier tests that encoded the defect were
  rewritten against bound host checking, not weakened).
- `pytest experiments/008_delusional_idea/round_005/tests -q` → **16 passed**.
- `cargo test --offline` in `omega_engine/gate` → **5 passed** (incl.
  exhaustive 64-combination domain test).
- `git diff --check` → clean.
- Offline entry point: `python experiments/nvidia/omega_engine_v0.py
  --round-dir /tmp/offline1598 --offline-demo` → VERIFIED (synthetic),
  replay CHECKER_REEXECUTED, ablation split 3 VERIFIED / mono 3
  DIAGNOSTIC_ONLY, atlas verified binding with ledger status OPEN
  unpromoted.
- Real Lean v4.35.0 (`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`):
  bound checker PASS on `theorem t : 1 = 1 := rfl` with axiom audit
  `axioms=[]` and toolchain recorded; sorry FAIL; false statement FAIL;
  unapproved import INVALID_WITNESS. Stub-lean tests are plumbing only.

### Limitations / not established

- Lean isolation is subprocess + scrubbed env + tempdir + import/command
  restrictions, not a proven sandbox; do not run hostile source expecting
  containment beyond that.
- Checker reexecution establishes the recorded requests check out now;
  it does not prove the original run happened as recorded.
- Ablation/offline counts are synthetic plumbing; no immune-separation,
  new-math, or epistemic-correctness claim. Live model calls NOT_RUN.
- Roster availability `unknown` rows are not verified available; no
  prices are asserted (cost_units are accounting units).
