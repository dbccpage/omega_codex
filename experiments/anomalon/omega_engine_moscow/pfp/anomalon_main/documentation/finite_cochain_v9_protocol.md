# Finite cochain v9 protocol: workspace parity, frozen before paid calls

2026-11-09. Authorized by the author ("go v9") after the v8 audit
(`/mnt/project-files/reports/finite_cochain_v8_audit_2026-11-09/report.md`).
v8 and its evidence are unchanged; a manifest without `study_version` replays as v8.
AuthorityEffect: None. The model proposes every certificate, and the native host only checks it.
No sought value, potential, dual witness, cycle decomposition or private oracle enters a participant prompt.

## Question

v8 ended 0/60 on every arm. Every reply put phi1 = "0" and all-zero vectors, at a median of
310 output tokens. That is a floor caused by the arena: the model had no room to work, and
feedback named only a gate. It does not compare the protocols. v9 asks one bounded question:
**once every arm gets the same working room and the same value-free residual feedback, does
any arm leave the floor, and if so, does B beat A under the declared rule?**

## Arena changes (the only differences from v8)

1. **Thinking.** Every call uses `thinking: {"type": "adaptive"}`, `output_config.effort:
   "medium"`, `max_tokens: 8000`. The audit proposed a 2000-token thinking budget; Haiku 5.5
   rejects `budget_tokens` with a 400, so adaptive thinking at a fixed effort is the nearest
   equal-for-all setting. Thinking tokens bill as output and count inside the 8000 cap.
   Equal settings do not imply equal thinking spent; tokens are reported per arm.
2. **Residual feedback.** After a rejected candidate the host emits value-free predicate
   residuals: `gate:location:field:failed predicate[:position]`, e.g.
   `G1_SCHEMA:cert0:dual_witness:LENGTH_EXPECTED:7` or `G3_WITNESS:cert0:dual_witness:D0_TRANSPOSE_W_NONZERO:3`.
   The grammar is `^G[1-5]_[A-Z]+:(envelope|answer|cert[01]|gauge[0-9]{1,2}):[a-z0-9_]+:[A-Z0-9_]+(:[0-9]{1,2})?$`.
   It has no `/`, `-`, `.` or space, so it cannot carry a rational. A position is a
   coordinate index or a public dimension, never a value. At most 24 tokens are sent per reply.
   A gets them in its CHECK result history row, and B and Bminus get them in P3 repair. P4
   challenge gets none. Tests pin that residuals are empty exactly when the native checker
   accepts, over all 50 controls and 350 mutations.
3. **Fresh draw.** Seeds: tasks 2026110920, calibration 2026110921, schedule 2026110922; prefix
   `fqm9`. The freeze refuses any identity that is also in the v8 draw or in the v8 pilots.
4. **Integer timing.** Pacing uses `time.monotonic_ns()` and latency receipts record integer
   `nanoseconds`. v9 adds no floats.

Unchanged from v8: G1–G5 predicates, the native checker, the private oracle and the
independent shadow check, the arm definitions and call ceilings (four calls per arm and task;
B/Bminus at most three candidates), the structured-output grammar given to every arm, the
model `claude-haiku-5-5` direct through Anthropic, one sample per task and arm, and no
hidden retries or parser repair.

## Population

The main population is 40 tasks: 10 exact (3 with harmless missing bridges), 10 closed, 10
faces (2 with harmless missing bridges), 5 underdetermined-faces and 5 underdetermined-closed.
That gives 30 determined and 10 underdetermined targets. Calibration uses 10 disjoint tasks:
8 determined (2 with harmless missing bridges) and 2 underdetermined.

## Phases, budget and stops

All figures are rated microUSD at $0.10/M input and $0.50/M output, the rates in the v8
protocol. Accounting holds 2x before each HTTP call and stops at 80% of each scope.

| item | microUSD |
|---|---:|
| prior reserve (thread/app work plus v8 rated spend) | 2,763,717 |
| calibration, one scope, arm A only, 10 tasks | 200,000 |
| main, 8 scopes x 143,750 (5 tasks x 3 arms each, 60-call cap) | 1,150,000 |
| **total** | **4,113,717** (cap 5,000,000) |

New money is at most $1.35. No replacement allowance is minted, and the second pilot slot is 0.

**Calibration gate** (`calibration_outcome`, integers only, checked in this order):

1. `NOT_ADMITTED_MECHANICS` if fewer than 8/10 sessions produced a schema-valid bound reply.
   The usual v8 mechanics also apply: exact offline replay, shadow agreement, settled accounting.
2. `FLOOR_PERSISTS` if fewer than 2/10 tasks were accepted with an independently correct certificate. The study ends here; the
   arena is still not able to separate the arms, and no main run is made.
3. `BUDGET_PROJECTION_EXCEEDED` if `spent x (6 x 10 + calls) x 40 / (calls x 10)` exceeds
   600,000. This projects A's calibration rate across all three arms (A's own calls plus six
   for B/Bminus per task) over 40 tasks. Zero calls also fail this gate.
4. Otherwise `CALIBRATION_PASSED_MECHANICS_FLOOR_AND_PROJECTION`, which is the only
   admission string the main runner accepts.

Calibration tunes nothing. It never reads main outcomes, and passing it changes no prompt.

Stops apply in every phase: unknown billing, ambiguous transport, source or task drift,
provider or effort drift, an exhausted scope, a residual emitted on a shadow-correct
candidate (`CHECKER_DEFECT`), or any native/shadow contradiction.

## Decision rule (fixed now)

The primary metric is final protocol acceptance together with an independently correct
certificate, on the 30 determined targets.

- **FLOOR_NO_COMPARISON** if every arm has at most 2/30. The report then says the floor
  persists under workspace parity, and draws no arm comparison.
- Otherwise **B wins** if it gains at least 4/30 over A without more false accepts. As an
  alternative, B also wins on an exact determined tie plus at least 3/10 more correct refusals,
  with no more than 2/30 more over-refusals and no more false accepts.
- Otherwise **no win**. Comparisons with Bminus are descriptive, and paired McNemar values
  are descriptive only.

These thresholds scale v8's 6/60, 5/20 and 3/60 to the smaller population.

The report also gives per-arm counts of placeholder replies (zero phi1 and zero vectors),
dimension errors, unchanged follow-ups, thinking and output tokens, and rated cost.

## What v9 cannot show

- A positive result covers this finite, constructed cactus population only. It says
  nothing about QM or general maths.
- 40 tasks with one sample each has low power. "No win" is not evidence of no effect.
- Adaptive thinking is an equal setting, not equal compute.
- Residuals change both A's tool and B's repair at once, so v9 cannot separate the
  effect of residuals from the effect of thinking.
- Calibration uses arm A only, so the gate can stop the study before B is ever seen.
  That is deliberate: if A cannot leave the floor, the arena has not been fixed.

## Custody

Custody follows the v8 rules. The freeze writes to two exclusive roots outside the checkout,
together with the packed native executable, source hashes, the schedule and the rates. The
runner keeps every wire request and reply, every reservation and accounting database, and
every candidate. Offline replay reruns the native checker and controller from the raw
replies. Export carries a full ZIP inventory. No key or `.env` enters evidence.
