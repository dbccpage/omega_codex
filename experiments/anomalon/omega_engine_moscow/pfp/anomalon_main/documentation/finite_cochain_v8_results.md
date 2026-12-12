# Finite cochain v8: matched Claude study results

> Storage update (2026-11-09): the intact `evidence/finite_cochain_v8/` package referenced below now lives at `omega_engine_operations/evidence/finite_cochain_v8/` from the repository root. All evidence and archive bytes are unchanged; the relocation witness is `omega_engine_operations/documentation/ci_repair/native_layout_relocations.json`.

2026-11-09. NO_WIN_ON_PREREGISTERED_RULE. The study completed all 80 frozen tasks across three arms (240 task/arm sessions).

This measures exact rational certificates on finite cactus cochain complexes. It does not measure general prompt improvement, arbitrary maths/QM reasoning, or a derivation of quantum mechanics. The 60 determined / 20 underdetermined split and decision rule were frozen before main calls.

| Arm | Correct determined /60 | Certified refusals /20 | Proposed over-refusals /60 | False accepts | G1-invalid replies | Calls | Rated USD |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 0 | 0 | 56 | 0 | 39 | 133 | $0.116472 |
| B | 0 | 0 | 55 | 0 | 33 | 240 | $0.293621 |
| Bminus | 0 | 0 | 54 | 0 | 30 | 240 | $0.295246 |

A is the plain agent with the same host checker through CHECK/FINAL. B is derive/check/repair/challenge. Bminus disables terminal refusal and challenge. All arms used direct Anthropic claude-haiku-5-5, thinking disabled, the same provider JSON grammar, input definitions/checker guidance, four-call ceiling and 3000-token output cap. Actual calls differ because the policies and model terminal choices differ.

## What the measurements support

Before challenge, independently checked mathematical acceptances were A=0, B=0, Bminus=0 across 80 targets. Final protocol acceptance is reported separately above. Live challenge calls: 0. Exact paired determined-task comparisons: `{"B_vs_A": {"b_only": 0, "exact_mcnemar_p": 1.0, "other_only": 0}, "B_vs_Bminus": {"b_only": 0, "exact_mcnemar_p": 1.0, "other_only": 0}}`.

No observed false accept is a bounded observation over these proposals, not proof that the checker has no defects. The independent graph/cycle checker agreed with every substantively evaluated native verdict. Malformed here means G1-invalid envelope/schema, which includes binding/type/shape failures; it is not synonymous with JSON syntax errors.

Main gate-failure counts by call: `{"G1_SCHEMA": 102, "G3_WITNESS": 511, "G4_COUNTERMODEL": 483}`. These are correlated attempts, not independent task trials. A rejected UNKNOWN is not a certified refusal.

All arms are at an empirical floor: none produced an accepted certificate or certified refusal. The improvement rule was not met; this is neither a demonstrated PFP benefit nor a general proof of ineffectiveness. Live repair was attempted, but the study could not measure the challenge stage on a genuinely solved model proposal.

## Pilot and spending custody

Original pilot: 30 settled calls, $0.032678; no bound JSON from A, though B/Bminus eventually returned bound replies. Mechanical admission failed. The preserved amendment added identical provider JSON grammar and clarified host CHECK dispatch, without changing task mathematics, private truth, strict local scorer, or main tasks. Second pilot: 9 sessions, $0.025700, independently replayed and financially audited. Accuracy was not a pilot admission criterion.

Main rated usage cost: $0.705339. Both pilots plus main: **$0.763717**, 666 unique provider generations. With the conservative $2 historical-thread reserve: $2.763717, below the $5 cap. The full allocation plan, including unused allowances, was $4.90. No unknown/held charges remain in these study ledgers. The historical reserve is not a claim that $2 was billed; earlier/app charges are not fully invoice-reconciled.

Rates are observed usage multiplied by the pinned official $0.10/M input and $0.50/M output short-context rates, rounded up per call to microUSD. Anthropic did not supply per-call USD prices. These are rated estimates, distinct from provider invoices or a vendor-enforced hard account limit. Canonical accounting placed conservative holds before HTTP; no hidden retries or model/provider fallback were used.

## Reproduction and limits

Provider-ready source commit: `86897daa453b75c74934e03458831c0182b1192e`. Freeze SHA-256: `8d74300729cb4b915ec395961b547edfce557ba89ec95b90bfdbe808c7b946cf`. The original and amended freezes, raw requests/replies, reservations, SQLite receipts, native executable, source snapshot, private oracle and mirrored artifacts are preserved. See `evidence/finite_cochain_v8/custody.json` for archive hashes.

Relevant regression suite: 195 Python tests passed, zero failures/errors/skips. It includes all 80 native positive controls, adversarial certificates, independently labelled ambiguity/harmless-missing cases, fixture provider accounting, deterministic policy replay and ZIP tamper detection. Every live stage and policy was replayed from retained provider bytes; quote/rating/request/action/wire bindings and ledger sums were checked offline. Old v4-v7 and host preflight evidence remain unchanged. No new Rust build, full workspace/Lean verification, browser/UI exercise, merge or deployment was performed in this round.

Remaining limitations: one narrow generated arena; one inexpensive model configuration with thinking disabled; model ID is recorded but backend weights are not independently version-attested; A uses an application-level text tool protocol rather than native vendor tools; no arithmetic/code-execution tool; bounded failure codes may provide little repair assistance; Bminus combines two removed features; native host, runtime, local filesystem custody and private oracle are trusted components with finite adversarial test coverage. ZIPs contain a Windows binary and Python source provenance, not a hermetic cross-platform release. Raw vendor bodies are retained, but are not cryptographically signed vendor invoices.

Any stronger-model calibration, native tool interface, candidate-specific diagnostics or task-difficulty change belongs to a new preregistered study with fresh tasks and explicit spending limits. Do not retune these held-out tasks or scorer after observing their failures. The Claude handover provides the next review prompt.
