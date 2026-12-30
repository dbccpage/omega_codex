# OEOS Reconstruction 001 — Status

## Directory discrepancy (stated plainly)

The assignment names `omega_engine/OS/`. The actual directory at main
`d3e0726a8d1c272a0f560a0513f7f22af3bb5121` is lowercase
`omega_engine/os/`, containing only the two merged sources. On a
case-sensitive filesystem the uppercase path would create a separate
directory, so all deliverables are in `omega_engine/os/` beside the
sources. CHECKED.

## Line counts (mechanically generated, `wc -l`)

| File | Lines |
|---|---:|
| `mergedpython.py` (original, untouched) | 25,697 |
| `mergedmarkdown.md` (original, untouched) | 146 |
| `OS.lean` (new kernel) | 1,489 |
| `Tests.lean` (new executable fixture) | 298 |
| `RECONSTRUCTION.md` | 276 |
| `ARCHIVE.md` | 244 |
| `lakefile.lean` | 12 |
| `lean-toolchain` | 1 |

Original blob SHAs recomputed from fetched bytes and matched main:
`mergedpython.py` 969,539 bytes, blob
`64c2428be410637f76677afc6b87f527f0edd2ee`; `mergedmarkdown.md`
7,460 bytes, blob `e5996a202776cef43439be719dab43f3532dd60f`. CHECKED.
The assignment's "approximately 25,700 / 147" is 25,697 / 146 by
newline count.

The executable kernel plus its tests is 1,787 lines against 25,697
lines of concatenated Python — but that ratio is **not** a compression
ratio and is not claimed as one: only 3,258 of the Python lines
(KEEP 1,325 + COMPRESS 1,933) were kernel material at all. The rest was
displaced (MOVE 7,123), deferred (9,030), external (4,419), forgotten
(1,776), or unresolved (91), with knowledge preserved in `ARCHIVE.md`.
Source retirement is not earned by this iteration and is not proposed:
the merged files stay exactly as they are. `ARCHIVE.md` is an index of
displaced knowledge, not a demonstrated replacement for the merged
sources; do not delete them on the strength of this PR.

Repair pass (review R01–R06; PR #1542 was merged to main at
`f7b19f2b` during the repair, so this lands as a follow-up PR):
`OS.lean` grew 932 → 1,489
lines and `Tests.lean` 214 → 298, almost all of it the
well-formedness predicate and its preservation proof, attempt identity,
snapshot consistency, and their negative controls. No new architecture,
no module split, no production features.

## Capabilities

- **Retained (KEEP, 2 segments / 1,325 lines)**: governed task domain
  and driven ports — 11-state lifecycle, exact allowed-transition
  graph, terminal set, five capability facets, executor/verifier
  disposition separation. IMPLEMENTED in `OS.lean`; distinctions
  PROVED where listed below. Repair additions (R01–R04):
  `Task.WellFormed` invariant with admission/step/replay preservation,
  `AttemptId` execution-attempt identity bound through verification
  and receipts, capability-snapshot consistency failing closed, and
  duplicate-refusing queue well-formedness.
- **Compressed (10 segments / 1,933 lines)**: task service transitions,
  executor catalog capability binding, shadow host/receipt models,
  fixture adapters, two plain CAS contracts (contract only), and the
  distilled test controls. IMPLEMENTED as `admit`, `step`, `replay`,
  `Queue`, `receiptOf`/`checkReceipt`, and `Tests.lean`.
- **Displaced (MOVE, 26 segments / 7,123 lines)**: Prompt Civilization,
  immune/antibody system, solver arena and routing, experience memory,
  route/skill records, PacketSeat, WDP/theory wire builders, native
  exact-math carriers, classifier evaluation. Not OEOS. Contracts in
  `ARCHIVE.md`; no code moved in this iteration (outside authorized
  directory). CHECKED as inventory; migration NOT_RUN.
- **Deferred (29 segments / 9,030 lines)**: daemon/HTTP API/CLI,
  checkout lease, persistence shell (idempotency, outbox, recovery),
  native Rust host seam, genesis report episodes, IC custody
  migration, and their tests. Contracts in `ARCHIVE.md`. NOT_RUN.
- **External (9 segments / 4,419 lines)**: SHA-256 binding, encrypted
  CAS, DPAPI key protection, Windows DACL/job isolation, native
  process seam, event-chain native verifier. Kernel fails closed:
  `requestExternal` always returns a typed
  `Refusal.externalUnavailable`. PROVED (`external_always_refuses`).
  No placeholder authorization, no substitute hash.
- **Forgotten (26 segments / 1,776 lines)**: retired higher-operad
  stubs, lazy Python package machinery, SQLite migration framework,
  Python-only guards and duplicate retirement tests. Reasons in
  `ARCHIVE.md`.
- **Unresolved (1 segment / 91 lines)**: `auto-review-agents` skill
  adapter owner (L10100-10190). UNRESOLVED — Jeremy to assign.

## Kernel design (`OS.lean`, one file, Lean core only, no Mathlib)

Closed inductives: `TaskState` (11), `HostCapability` (8), `Facet`,
`ExecutionDisposition`, `VerificationDisposition`, `Outcome`,
`ExternalKind`, `Refusal` (typed failures, no strings), `Event`,
`VerificationStatus`, and `AuthorityEffect` with sole constructor
`none` — there is no type converting host capability to semantic
authority. Distinct identity wrappers `TaskId`/`ExecutorId`/
`VerifierId`/`AttemptId`. Exact-natural `Budget` with componentwise
`charge` of caller-declared charges (accounting, not measured
consumption — R05). Pure deterministic `step` transition function;
`replay` fold; bounded FIFO `Queue` with no eviction and duplicate-id
refusal. Admission and preflight require every required capability
*consistently observed* and *available* (all five facets
observed-true), not merely registered; contradictory snapshot records
refuse with `Refusal.contradictoryCapability` (R03). `start` assigns
the next attempt identity; `finishExecution` is running-only;
`verify` is verifying-only, must name the exact attempt
(`Refusal.staleAttempt` otherwise), and requires a verifier numerically
distinct from the executor (R02). Distinct numeric identities model
seat separation; they do not establish actual independence, and
attempt binding is to modeled identity, not result content (no digest
exists here; SHA-256 remains external/fail-closed). `Task` remains a
public structure — inconsistent combinations are constructible by
hand — but `Task.WellFormed` is established by admission and preserved
by every successful step and replay (R01). Receipts carry the attempt
identity; `checkReceipt` is an internal-consistency check against the
modeled task record, not independent verification that execution
occurred (R06). The queue and lifecycle remain separate models: queue
well-formedness (no duplicates, within capacity) is preserved by
enqueue, but membership↔lifecycle consistency is not modeled and this
is not a complete scheduler (R04).

## Theorems — PROVED (46 public + 7 private components, audit 53/53)

Budget: `charge_zero`, `charge_steps_add`, `charge_wall_add`,
`charge_cost_add`, `charge_none_of_steps_over`.
Capability: `available_registered`, `available_authorized`,
`registered_not_available`, `snapshotAvailable_false_of_inconsistent`.
Graph: `terminal_no_allowed`, `completed_only_from_verifying`,
`finish_target_ne_completed`, `unknown_distinct_and_recoverable`,
`allowed_preflight_iff`, `allowed_running_iff`.
Outcome separation: `budgetExhausted_ne_obstruction`,
`cancelled_ne_failed`, `statusUnknown_ne_failed`.
External: `external_always_refuses`.
Admission/queue: `admit_refuses_contradictory`, `admit_ok_consistent`
(admission success implies snapshot consistency for required
capabilities), `admit_refuses_unavailable`, `admit_ok_submitted`,
`admit_wellFormed`, `enqueue_duplicate_refuses`,
`enqueue_preserves_wellFormed`, `enqueue_preserves_existing`,
`enqueue_full_refuses`.
Transitions: `step_terminal_refuses`, `step_preserves_identity`,
`step_budget_nonincrease`, `step_allowed_or_same`,
`step_invalid_refused`, `step_completed_only_via_verify` (now with
exact attempt binding), `executor_success_not_completed`,
`cancel_distinct`, `cancelRequested_monotonic`, `step_nonterminal`,
`Task.WellFormed.verification_none`, `step_preserves_wellFormed`.
Replay: `replay_append` (deterministic replay composition),
`replay_preserves_wellFormed`.
Receipts: `receipt_authority_none`,
`receipt_unverified_without_verification`, `checkReceipt_sound`,
`checked_verified_receipt` (now with attempt).
The 7 private `step_wf_*` component theorems assemble into
`step_preserves_wellFormed`; they are counted in the audit, not in the
public theorem count.

Axiom audit: `#print axioms` run for all 53 theorems (46 public + 7
private; audit file kept outside the deliverable directory). Result:
10 depend on no axioms, 21 only on `propext`, 22 on `propext` and
`Quot.sound`. No `sorryAx`, no invented axioms, no `Classical.choice`.
CHECKED by execution in this repair pass. Grep confirms no
`sorry`/`axiom`/`admit` tactic in `OS.lean`/`Tests.lean` (the word
"admit" occurs only as the admission function name). CHECKED.

These proofs establish properties of the pure transition function
only. They do not establish correctness of any external service,
operating-system effect, native compiler behavior, or the Python
implementation. ASSUMED: nothing beyond Lean core semantics.

## Review findings R01–R06 — disposition

- **R01 (P1) Task invariants** — FIXED to the extent stated:
  `Task.WellFormed` (budget ≤ ceiling; execution/verification records
  belong to this task and a started attempt; verification only on
  terminal tasks naming the verified attempt, verifier numerically
  distinct; running/verifying have executor + started attempt;
  verifying rests on successful current-attempt execution by the
  recorded executor; completed rests on accepted verification of that
  attempt; outcome absent exactly in resting non-terminal states;
  cancelled carries flag + outcome). `admit_wellFormed`,
  `step_preserves_wellFormed`, `replay_preserves_wellFormed` PROVED.
  Four hand-constructed ill-formed tasks (completed without
  verification, budget over ceiling, foreign execution record, running
  without executor) are executable negative controls. The structure
  stays public; no dependent hierarchy was introduced. Invariant
  preservation is established for this predicate over kernel-API
  transitions — not for arbitrary hand construction, and not Python
  behavioral equivalence.
- **R02 (P1) Verification identity** — FIXED as modeled: `AttemptId`
  assigned at `start`, carried by execution/verification records and
  receipts; `verify` naming a stale attempt refuses typed
  (`staleAttempt`); two same-executor executions are distinguishable
  (executable control). FENCED: distinct numeric executor/verifier ids
  model but do not establish actual independence; binding is to
  attempt identity, not result content (no digest; SHA-256 EXTERNAL).
- **R03 (P1) Conflicting capability observations** — FIXED:
  `snapshotConsistentFor`/`SnapshotWellFormed` defined;
  `snapshotAvailable` is false on contradictory snapshots; admission
  and preflight refuse `contradictoryCapability` before availability;
  `admit_refuses_contradictory` + `admit_ok_consistent` PROVED; the
  review's A/B snapshot is an executable negative control.
- **R04 (P2) Queue/lifecycle separation** — PARTIALLY FIXED, remainder
  FENCED: `Queue.WellFormed` (no duplicate ids, within capacity),
  duplicate enqueue refuses typed, preservation PROVED. Queue
  membership ↔ task lifecycle consistency is still not modeled; not a
  complete scheduler.
- **R05 (P2) Budget accounting ≠ enforcement** — FENCED, wording
  retained and strengthened in `OS.lean` (`Budget`, `ExecutionRecord`)
  and here: charges are caller-declared; proofs establish arithmetic
  of declared charges, not measured consumption.
- **R06 (P2) Receipt consistency ≠ independent verification** —
  FENCED, claims rescoped in `OS.lean` (`checkReceipt`), here, and the
  PR description: `checkReceipt t (receiptOf t)` is internal
  consistency within the pure model. The fabricated-receipt control
  shows the consistency check catches mismatched fields; it does not
  establish execution occurred or external validation.

## Evidence assessment

| Claim | Status |
|---|---|
| Lean-native kernel exists | CHECKED |
| Original sources preserved by PR | CHECKED |
| Architectural separation | CHECKED |
| 46 public theorems (+7 private) compile | CHECKED (this pass) |
| No `sorryAx` dependencies | CHECKED (53/53 audit) |
| 37 executable tests pass | CHECKED (this pass) |
| Task invariant preservation | PROVED for `Task.WellFormed` over admission/step/replay; hand-constructed tasks can still violate it |
| Attempt-identity binding | IMPLEMENTED + CHECKED; independence/content binding NOT ESTABLISHED |
| Contradictory snapshot cannot authorize | PROVED + CHECKED |
| Queue duplicate refusal / WF preservation | PROVED + CHECKED; scheduler consistency NOT ESTABLISHED |
| Budget resource enforcement | NOT IMPLEMENTED (declared-charge accounting only) |
| Receipt as independent verification | NOT ESTABLISHED (internal consistency only) |
| Full Python behavioral equivalence | NOT ESTABLISHED |
| Production OS | NOT IMPLEMENTED |
| Native Lean executable fixture | CHECKED (this pass) |

## Compilation and tests — actually executed

Toolchain: repository root and `fm/lean/lean-toolchain` both pin
`leanprover/lean4:v4.33.0` (CHECKED via connector); that toolchain is
installed locally and is pinned again in `omega_engine/os/lean-toolchain`
so the directory builds standalone. Local elan also has v4.10.0 and
v4.35.0; neither was used. Minimal `lakefile.lean` (12 lines) inside
the authorized directory only: `lean_lib OS`, `lean_exe Tests`.
No Mathlib, no other dependencies.

Commands run in `omega_engine/os/` (clean tree, `.lake` removed first):

```text
$ lean --version
Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)
$ lake build
Build completed successfully (6 jobs).        # exit 0
$ ./.lake/build/bin/Tests
PASS admission+execution+verification completes
... (37 PASS lines) ...
receipt: task=1 state=OEOS.TaskState.completed outcome=some (OEOS.Outcome.completedVerified) verification=OEOS.VerificationStatus.verifiedBy { raw := 9 } { raw := 1 } authorityEffect=OEOS.AuthorityEffect.none
37/37 checks passed                          # exit 0
```

CHECKED by execution in this repair pass (clean tree, `.lake`
removed). The 37 checks include negative controls: invalid transition,
terminal-state refusal, budget exhaustion, registered-but-unavailable
and absent capability admission refusal, contradictory-snapshot
admission refusal, same executor/verifier refusal, stale-attempt
verification refusal, fabricated verified receipt failing the
consistency `checkReceipt`, cancellation ≠ failure, unknown ≠ failure
with recovery, obstruction ≠ budget exhaustion, external
crypto/database fail-closed, queue-full no-eviction, duplicate queue
enqueue refusal, and four ill-formed hand-constructed tasks. Controls
can fail: a mutated copy (expected remaining cost 971 instead of 970)
printed `FAIL budget charged exactly …`, `36/37 checks passed`,
exit 1. CHECKED (mutant kept outside the deliverable directory).

Not run: no HTTP server, database, live model call, shell execution,
or filesystem mutation was performed or is implemented. The native
executable is a deterministic fixture (`Tests`), not `omega_engine.exe`
and not a production service. Production readiness is not claimed.

## Unresolved dependencies and remaining obstructions

- UNRESOLVED: `auto-review-agents` adapter ownership (above).
- UNRESOLVED: `final_omega_engine_system_architecture_20260812.md`
  named as baseline in mergedmarkdown.md; not in this directory, not
  fetched (outside authorized scope).
- External adapters owed before any live use: SHA-256/event-chain
  binding with pinned tip, encrypted CAS + DPAPI (Windows) or
  equivalent key protection, process isolation/sandbox, PostgreSQL
  persistence shell (idempotency/outbox/recovery), loopback daemon/API
  if still wanted, native host seam to
  `src/omega_engine/symbol_game_runtime/`. Each fails closed until
  built. `src/omega_engine/` existence and crate listing CHECKED;
  its contents were not read and the Rust workspace was not modified.
  `omega_engine/crates_rs/` does not exist at main (CHECKED); no
  reference to it exists in the merged Python (0 hits).
- fm/lean mathematics was not modified; no new mathematical
  abstraction was needed, so none was invented. The kernel's
  `Outcome.mathematicalObstruction` is a reported disposition, not a
  mathematical object.
- Budget model covers steps/wall/cost ceilings from `ActionLimitsV1`;
  charges are caller-declared and enforcement of wall-clock and cost
  against real effects is external and NOT_RUN (R05). Queue/lifecycle
  scheduler consistency is not modeled (R04). Executor/verifier
  independence and result-content binding are not established (R02).
  Receipt checking is internal consistency only (R06). `mutating` is carried on the task; the checkout-lease
  semantics that gave it force are DEFERred (ARCHIVE.md).
- Identity/provenance handles are naturals in the kernel; binding them
  to repository/HEAD/policy digests (Python `TaskEnvelopeV1`) requires
  the external custody/crypto adapters and is NOT_RUN.
