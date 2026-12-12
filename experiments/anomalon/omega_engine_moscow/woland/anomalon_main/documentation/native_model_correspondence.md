# Checked native/model correspondence and selected session repair

AuthorityEffect: None. HoTT goals were removed by the user on 2026-10-16.

The runtime reuses the existing Rust normal form, inventory, PFP stage runner,
native observation owners and selected DPO rule. There is no new operad crate,
wire protocol, provider route or concurrency mechanism.

## Delivered boundaries

| Mission | Implementation and limit |
| --- | --- |
| A1: colours | Existing ten coarse colours and schema-bound RawSpan, GateWitness, CochainDefect and TerminalStatus refinements remain unchanged. Port names retain provenance; colour/schema determine native type compatibility. |
| A2: operators | Existing Hella, Begemot, Koroviev and Margarita typed operations retain their public signatures. The fifth operation is the host-only selected-session hint below. Persona names confer no authority. |
| A3: composition | Existing ordered trees, explicit input permutations, nested `i+j`/disjoint laws and native routing remain authoritative. Every native reply is checked against its complete inventory, wire, normalized declarations, boundaries and execution plan before effects. The eleven-stage adapter forwards the actual occurrence-check port. |
| A4: rejection | All 22 primary gates have explicit capabilities and outcome classifications. Only host-replayed finite or attempt-policy failures create checked rejection occurrences; their grades differ. Missing witnesses, invalid bindings, untrusted observations and forwarded refusals cannot create bottom. Gate 03 has no negative predicate branch. |
| B: selected DPO | The existing complete retained-session view and root-preserving hint span have both pushout universal properties, explicit fresh-occurrence correspondence and protected-query preservation. The selected hint is now an executable operation using the actual original-task callback. This is not arbitrary DPO confluence or a graph-changing cochain BQNF theorem. |
| D: concrete owners | Sealed native gate selectors, strict 22-gate Pydantic contracts and central WolandFormal proofs remain in their existing owners. The new Lean module consumes actual native JSON rather than assuming an uninterpreted serialization isomorphism. |

`contracts/operad_realization_v1.py` preserves the complete native `normal_form`.
Its immutable `NativeModelBinding` retains operation provenance, exact input
order, inverse routing, full plan, root reference and distinct postorder paths.
Repeated operation identifiers remain separate occurrences. Structural identities
have no operation occurrence; nullary operations have one.

The host stores actual executed steps separately from this full static syntax.
When an occurrence checker exposes `bind_native_model`, the runtime binds it
before dispatch and records the optional `omega.oewas.run_receipt.v5` projection.
Each actual snapshot's execution metadata includes its model digest, ordinal,
tree path and argument/result references. Earlier v2/v3/v4 projections and the
`InvocationSnapshot.v1` digest remain unchanged when this extension is unused.
Neither raw JSON nor a receipt selects or authenticates a host checker.

`NativeModelBridge.lean` decodes the existing planar/reindexed JSON, preserves all
three port and eleven operation fields, checks stored boundaries and typing, and
constructs the external-input bijection. Its round trips and decoded-occurrence
quotient theorem concern this concrete model. Hashing, executable provenance,
host evidence and inventory admission remain explicit runtime obligations;
Rust/compiler verification is not claimed. The original module census checked
536 declarations, including 222 theorems: dependencies stay within
`propext`, `Quot.sound` and `Classical.choice`, with 151 transitive choice users
in the JSON-library path. Permutation reconstruction, ordered boundary,
postorder and quotient proofs use only `propext`/`Quot.sound`. No Genesis or
Level Engine axiom policy was changed.

## F1: concrete Gate14 finite transport bridge

The selected native owner is `primary_gates.rs::natasha_legacy`, including the
existing `woland.pfp-transport-pool.v2` expansion. Its finite predicate is exact
UTF-8 byte equality, an empty dropped-coordinate list and equality of coordinate
sets. Coordinate order and duplicates are immaterial. Neither SHA agreement nor
this predicate authenticates a sender or proves that a provider received a prompt.

`gate14_transport_projection` validates the native text/checksum, coordinate and
pool-index fields and retains their finite view under
`woland.gate14-transport-projection.v1`. The view has exactly these fields:
`schema_version`, `transport_profile`, `snapshot_id`, `origin_bytes`,
`received_bytes`, `origin_coordinates`, `retained_coordinates` and
`dropped_coordinates`. Bytes remain ordered integer lists; coordinates remain
the original lists. They are not normalized into lossy summaries.

The central Lean owner now provides `Gate14.Transport`, `decodeProjection`,
`preserves`, `byte_mismatch_refuses`, `dropped_coordinate_refuses` and
`coordinate_mismatch_refuses` in `Woland.NativeModelBridge`. The named bridge
`Gate14.byte_mismatch_projects_to_bottom` derives the selected Gate14 failure
from unequal byte lists and instantiates the existing hereditary rejection
theorem. It requires the actual decoded occurrence lookup, equal expected and
observed scopes, matching ordinal and operation, the current occurrence profile,
a decoded finite projection and three explicit `TrustBoundary` premises:

- `nativeReplayTrusted`: current selected source/binary and raw replay are trusted.
- `projectionFaithful`: the projected fields are those of that captured request.
- `modelBindingFaithful`: the binding names this decoded structural model.

These are environmental assumptions, not new axioms or a disguised premise that
the gate failed. The finite failure is derived from the actual byte mismatch.
The theorem does not prove Rust/compiler correctness, hash collision resistance,
OS capture authenticity or inventory admission. The bridge is scoped to this
byte-mismatch case; the companion finite coordinate controls do not establish a
theorem for every gate or arbitrary semantic prompt transformations.

Fresh checked Gate14 labels retain `finite_predicate_projection` and
`finite_predicate_binding` in the existing rejection scope. The binding is the
literal runtime view of `Gate14.Scope`: task/attempt, task digest, invocation
digest, operation ID/digest and ordinal, local argument/result JSON digests,
source profile, native model/binary digest, adapter source digest and gate
specification digest. Input/result/operation digests hash the exact immutable
UTF-8 JSON strings in `InvocationSnapshot`; the remaining scope values come
from the configured checker and retained native model. A Python-reference run
records an empty native-model digest and cannot supply the faithful decoded-model
premise. Replay reconstructs both views and refuses changed bytes, ordinal or
bindings. Contradictory PASS/REFUSE labels cannot replace the finite predicate.
Missing, invalid, unavailable, untrusted and policy-only results retain their
existing classifications. Earlier raw scope readers remain available without
repinning historical evidence to the changed adapter.

The selected module builds with Lean 4.34.0. Its current full census covers
**660 declarations / 266 theorems / 161 transitive choice users** and permits
only the existing `propext`, `Quot.sound`, `Classical.choice` policy. There are
no new axioms or incomplete proofs. The pure positive/negative byte and
coordinate examples are axiom-free; the generic mismatch lemmas use `propext`.
The bridge includes the existing JSON decoder path and therefore also inherits
`Classical.choice`. Original codec, graft, permutation and selected DPO proofs
are unchanged.

Focused verification used the retained host at
`.scratch/woland-hold-closeout/runtime/host.exe`: nine new finite controls plus
22 existing occurrence/model controls passed in one 31-case batch. They include
an actual checked native negative, child-before-parent stopping, unchanged replay,
altered projection/ordinal refusal, identity, nullary terms, repeated operation
IDs/colours and explicit permutations. The initial RED was the absent projection
API. Test setup also exposed a missing host path and Unicode canonical-JSON
escaping; neither was represented as a native mathematical defect.

```powershell
$env:OMEGA_SYMBOL_GAME_HOST = (Resolve-Path '.scratch/woland-hold-closeout/runtime/host.exe').Path
$env:TEMP = (Resolve-Path '.scratch/woland-history').Path
$env:TMP = $env:TEMP
.scratch/oewas012/venv/Scripts/python.exe -B -m pytest --override-ini addopts= -q omega_engine_woland/tests/test_gate14_finite_bridge.py omega_engine_woland/tests/test_gate_occurrences.py::test_actual_negative_projects_to_root_profile_before_parent_dispatch omega_engine_woland/tests/test_gate_occurrences.py::test_benign_transport_continues_without_inventing_rejection omega_engine_woland/tests/test_gate_occurrences.py::test_stale_candidate_attempt_or_native_capture_cannot_reuse_a_rejection omega_engine_operads/tests/integration/test_operad_realization.py --basetemp .scratch/woland-hold-closeout/pytest-finite-bound-final
& (Join-Path $env:ELAN_HOME 'toolchains/leanprover--lean4---v4.34.0/bin/lake.exe') -d lean4 build NativeModelBridge
```

The existing full-module census script and exact output are retained at
`.scratch/woland-hold-closeout/NativeModelBridgeCensus.lean` and
`finite-axiom-census.txt`; named dependencies are also printed by the module's
build. These finite checks grant no task, mathematical or publication authority.

## Existing host observers and staged use

`NativeGateOccurrenceChecker` accepts an actual `TeamworkAction` as
`action_context`. Its task bytes, selection, action identity and candidate text
must agree with the invocation and scope. For Gates 07, 15, 20 and 22 it consumes
the existing retained owning-host observations; it never dispatches a checker
or copies trust policy from model output. Use `scope.attempt_id=action.action_id`
and, where appropriate, `GateSubjectBinding(..., candidate_field="candidate")`
to identify the exact top-level text operand. Owner observations are measured
through the existing admitted recheck before this adapter consumes them.

New rejection labels use `woland.native-checked-occurrence.v2`. The explicit
readback decoder preserves v1 captures as historical, without silently applying
a changed checker to them. A completed failed Lean build/elaboration is a failed
certificate attempt under the selected successful toolchain; a timeout, missing
process, stale signature or failed toolchain remains unavailable verification.

Use `RunNativeStagedPfpUseCase(occurrence_checker=checker)` at the existing PFP
pipeline boundary. A checked Stage 2 rejection retains Stages 1–2 and stops
Stage 3 and later calls. Generic stage ports remain usable with explicitly
`UNBOUND` controller evidence. Claiming the canonical controller requires its
concrete version and complete current manifest before mode or model effects.

## Executable selected hint

```python
runner = TypedWolandOperad(native_host=current_host,
                         session_hint_checker=original_task_callback)
receipt = runner.execute("woland.session.insert-checked-hint.v1", [request])
```

`request` is a strict `SessionHintRequest` from
`domain/contracts/session_rewrite.py`, containing the existing `BoundReuseFile`,
`BoundReuseTask`, `BoundReuseChecker` and bounded fuel. The operator supplies
the callback; a request cannot select shell commands or another checker.
An outer Woland run supplies its existing admitted, ledgered recheck, preserving
the continuing evaluation allowance. The result is a small `SessionHintResult`
bound to the exact source, original task, checker, fresh result and DPO readback.
It does not copy the full transcript or change a prepared prompt. `Preserve`
concerns the protected source view and does not grant authorization.

Focused controls include swapped repeated-operation coordinates, tampered
ports/plan/wire, child rejection before parent dispatch, invalid controller
claims before effects, missing/stale observer evidence, source-preserving hint
composition and read-only replay of the exact retired Meron Git blob. Historical
source bytes are never rewritten to make current checks pass.

## Verification commands

Use the current independently built native host, with external temporary output:

```powershell
$env:OMEGA_SYMBOL_GAME_HOST = (Resolve-Path '.scratch/woland-correspondence/runtime/host.exe').Path
$env:WOLAND_TEST_LAKE_BINARY = Join-Path $env:ELAN_HOME 'toolchains/leanprover--lean4---v4.34.0/bin/lake.exe'
$env:WOLAND_TEST_LEAN_TOOLCHAIN = 'leanprover/lean4:v4.34.0'
$env:OMEGA_SANDBOX_HOST = (Resolve-Path '.scratch/oewas012/native-target/debug/omega-sandbox-run.exe').Path
.scratch/oewas012/venv/Scripts/python.exe -B -m pytest --override-ini addopts= -q omega_engine_operads/tests/integration/test_operad_realization.py omega_engine_woland/tests/test_typed_session_hint.py omega_engine_woland/tests/test_gate_occurrences.py omega_engine_woland/tests/test_typed_operad.py omega_engine_woland/tests/test_session_acset.py omega_engine_pfp/tests/test_native_staged_operad.py --basetemp .scratch/woland-correspondence/pytest-review
cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_operad_theory --lib kernel:: -j 1 --target-dir .scratch/woland-formal-rust
cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_woland --lib -j 1 --target-dir .scratch/woland-formal-rust
# From lean4/, using the existing pinned central workspace:
elan run leanprover/lean4:v4.34.0 lake build WolandFormal
```

The native host build uses `cargo build --offline --manifest-path
omega_engine/crates_rs/Cargo.toml -p omega_symbol_game --bin omega_symbol_game
-j 1 --target-dir .scratch/oewas012/native-target`; copy the resulting executable
to a fresh run-specific path, preserving earlier pinned hosts. The resource
controls use the existing `omega_sandbox` / `omega-sandbox-run` target. Missing
binaries or toolchains are unavailable prerequisites, with no fallback or skip.
These commands make no external provider calls. IDE billing remains unobserved.

## Observed integration, 2026-10-16

Run `06fc20931b9d463d87e9a352ab321400` used the shared IDE/PFP backend,
128-dimensional diagnostics, Forge organization and the full 22-role Retinue.
Actual worker identities are retained; this is not a claim of 22 independent
agents. No external provider dispatch occurred; IDE billing is unobserved.

The original checker was frozen before implementation at SHA-256
`117e3dab169e2f2ad59dfb7e5ae08f3cd77db23a3a45a4f7f374eb2509518dfb`.
Its initial preflight rejected five missing sources and the missing Lean root.
Two subsequently admitted evaluations each passed 192 owning Python tests,
33 operad-kernel Rust tests, 16 Woland Rust tests and the central 12-job Lean
build. These are the same suite run twice, not 384 distinct Python controls.

The workflow kept its original pinned host `05380c97…`. Candidate checks and
the registered typed-hint operation used the separately built host
`e4886095312ac27e9c43be02635ae7b5f763eedb3a6e091540b1db2a7d67d0b2`.
All 20 captured implementation source hashes remained unchanged through both
checks. The once-only AutoP/learning step recalled the already-applied binding,
controller and evidence-grade corrections without creating duplicate guidance.

The production hint ran through `TypedWolandOperad.execute`, with native term
`sha256:94748ab7c7ee583c8f8015cef08c4a3d3a029624dc14b9feaea3615bb1ec381d`.
It retained 5,913,692 exact source bytes in 361 documents, SHA-256
`e1687d98aa260556960c02c4d956983e33dbfc6d7b69d9525c5f0fa386aaa002`.
The graph changed from 48 to 49 parts and 47 to 48 links. Its injected callback
performed the already-budgeted second original-task check exactly once; the
continuing evaluation count is two. The result was `Preserve`, with
`authorized=false` and `AuthorityEffect: None`. Operation plus original check
took 93.58 seconds; that is one measured local demonstration, not a performance
or general repair-success claim.

The original checker output digests were
`4d790a5d740a861fdd591d8fa3a9142dbdce517734ceadeefe165fd79838213c`
and `84a2d637fbe48d7fe680f48caddc88a708df5ef7e1129657f41fcdb5e2a61e5b`.
Read-only Meron replay used retained Git blob
`b1633e8007f2fcf13b339cac9dbf714bb3d6edc6`; its historical bytes were unchanged.
The hard-link custody control required an unsandboxed temporary-directory run
after sandbox denial and then passed, without weakening the assertion.

The final learning-post Natasha diagnostic retained a genuine resource refusal:
its pooled payload was 88,545 UTF-8 bytes, but one retained prompt string was
79,314 bytes, above the unchanged 65,536-byte per-string limit. This is
`GATE_INPUT_TOO_LARGE`/unavailable transport verification, not evidence of
corrupted text or failure of either accepted original-task check. The old host,
raw capture and caps remain unchanged. Future prompt-context compaction needs
its own checked change; pooling alone does not solve an oversized individual
text. Keep actual artifact hashes in the existing host-result channel rather
than redundantly repeating large hash maps in candidate prose. This measured
limit is retained with the run and is not claimed repaired here.

The final state contains 33 observations, all 22 planned roles and 22 actual
IDE reply captures. Its SHA-256 is
`c8c27f2a4eda8372f6931dc6c09db0d66d8ffd2cf665b0c124d8790b1ce530b3`.
The shared backend reports `work_status=completed`, no next action and
`HOST_REPORTED_COMPLETE` learning. Its literal evidence verdict remains
`OPEN_RESIDUAL`, with no generic `original_task_outcome` value. Preserve that
distinction from the two accepted custom checker results. The final native
diagnostic has 24 HOLD, 9 BLOCKED, 1 PASS and the retained Natasha REFUSE;
coverage is complete, all-pass is false.

UNS and UTS were finalized through the existing canonical sink at
`_ic/woland/runs/06fc20931b9d463d87e9a352ab321400-9ba7166aa375` in the
primary checkout. The retained `summary.json` source history equals the final
saved state. Both projections identify history
`9ba7166aa375a06eae59330c16cf9d2fb5fa6fcd0887debfa20d0e9bc40e1944`;
UTS has 37 unique events, including all 33 captured actions, and completed
status. Canonical `novella.md` has SHA-256
`5fca3c4efe76bea2030b59dac2aa4040eba72bac4fe4b196900c59fb22f0bcb4`;
`uts.jsonl` has SHA-256
`045769807661045ee36bdb713c078f74fa171b535544d59ba07f072e87ac44d1`.
Their source references use `summary.json#/source_history`; working checkpoint
views instead refer to the adjacent state and consequently have different
bytes. Bundle hashes and exact source preservation were checked independently.

Automatic publication initially lacked filesystem permission. The following
existing reporting-only command finalized it with authorized canonical-sink
access; the state digest stayed unchanged and no check, model turn or learning
step was rerun:

```powershell
$env:PYTHONUTF8 = '1'
$env:PYTHONIOENCODING = 'utf-8'
$env:OMEGA_SYMBOL_GAME_HOST = (Resolve-Path '.scratch/woland-occurrences/runtime/host.exe').Path
.scratch/oewas012/venv/Scripts/python.exe -B -m omega_engine_woland.entrypoints.cli teamwork persist --state .scratch/woland-correspondence/teamwork.json
```

## Learning-context and missing-input repair, 2026-10-16

New runs use `context_profile=bounded-v1`, independently of their answer
format. Long earlier contributions and DDC certificate text use the existing
digest-reference view; the original seed, requirements, current candidate,
unresolved findings, checker and continuing budget remain explicit. Retained
history is unchanged. The complete serialized preparation must fit the existing
65,536-byte transport limit; oversized protected material refuses before
dispatch instead of being clipped. Use `--context-profile legacy-v1` only for
an explicit comparison. Restored historical runs retain their old profile.

Offline preparation of the actual retained Bezdomny learning action above,
using an explicit new source/profile binding, reduced the serialized transport
string from **79,314 to 49,263 UTF-8 bytes**. Natasha on the same pinned native
host returned PASS for the bounded preparation under its unchanged limit.
System/user sizes were 7,213/67,031 bytes before and 4,669/41,173 after. This is
a transport and preservation check, not evidence of better model answers.
The original saved state still hashes to `c8c27f2a…`; it was neither repinned
nor rewritten to manufacture a new historical result.

The new host advertises `pfp-intergates-source-v2`. New checkpoints negotiate
this profile; older captured profiles replay with their original semantics.
Missing measurements now return HOLD with exact `missing_inputs`, rather than
turning an absent summary or empty default payload into an apparent observed
defect. Supplied malformed types/hex remain BLOCKED, explicit bypass requests
remain BLOCKED, and observed failed descent remains DIVERTED. No measurement,
signature, consensus, or cognitive score is fabricated to clear a gate.

| Gate input | Available fact or remaining prerequisite |
| --- | --- |
| Hella/PFP-01 | Actual deterministic action syntax is retained. A cochain check still needs its carrier, omega, d0 and d1 inputs. |
| Natasha/PFP-14 | Actual captured and reconstructed PFP preparation bytes are compared. No captured turn means HOLD. |
| IG5 | Source, artifact, binary and catalog readback timing is measured by the host. |
| IG10 | Actual original-task command exit and output bytes are retained. These are not a signed checker attestation. |
| Other scientific, cognitive, consensus and resource predicates | Operator-selected measurements or authenticated observations remain required by their individual contracts. |

`native_gate_inputs` exposes missing operands and the exact captured result.
The default diagnostic policy records unresolved prerequisites beside the task
outcome. An explicit `require_pass` policy continues to stop on every non-PASS.
Thus software acceptance and the gate evidence ceiling remain distinct.

On the newly built candidate, a real pre-PFP checkpoint executed all 35
predicates and their ten target checks, then replayed the captures unchanged:
34 HOLD, one PASS (IG5), zero BLOCKED. All ten target admissions remained false.
This checkpoint intentionally has no captured prompt for Natasha. Its missing
scientific evidence remains unresolved; the repair removes false missing-input
BLOCKED results rather than claiming all gates passed. The older host's
historical results remain unchanged.

Build the native executable with the command above, copy it to a new immutable
run path, and point `OMEGA_SYMBOL_GAME_HOST` there. The owning checks are:

```powershell
$env:PYTHONUTF8 = '1'
$env:PYTHONIOENCODING = 'utf-8'
$env:OMEGA_SYMBOL_GAME_HOST = (Resolve-Path '.scratch/woland-learning-repair/runtime/host.exe').Path
$env:TEMP = (Resolve-Path '.scratch/woland-history').Path
$env:TMP = $env:TEMP
.scratch/oewas012/venv/Scripts/python.exe -B -m pytest --override-ini addopts= -q omega_engine_woland/tests/test_teamwork_learning_projection.py omega_engine_woland/tests/test_teamwork_gate_inputs.py omega_engine_woland/tests/test_teamwork_learning_context.py omega_engine_woland/tests/test_teamwork_native_host_facts.py omega_engine_woland/tests/test_prompt_transport_profile.py omega_engine_woland/tests/test_teamwork_native_gates.py::test_actual_native_checkpoint_captures_all35_and_checks_exact_raw_bytes omega_engine_woland/tests/test_teamwork_native_gates.py::test_five_current_checkpoints_keep_small_pfp_context_and_real_original_episodes omega_engine_woland/tests/test_teamwork_native_gates.py::test_frozen_v3_action_and_raw_pfp_bindings_replay_without_sends_or_repins omega_engine_woland/tests/test_teamwork_native_gates.py::test_rejected_learning_keeps_v4_native_finish_and_preserves_v3_route --basetemp .scratch/woland-learning-repair/pytest-acceptance
cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_woland --lib -j 1 --target-dir .scratch/woland-formal-rust
```

Active HoTT goals have been removed from this contract and the Woland epic;
historical observations and ordinary finite formal results remain intact.

The implementation run `6f461d8c65af483e9096fd9a6200ac36` retained the native
host pinned at intake (`e4886095…`) and its legacy prompt/source profiles.
It captured the complete 22-role roster: 21 actual IDE replies and Hella's
deterministic check. Worker identities are retained; these are not 22 independent
agents. The separate candidate host is `2fea061127223d3c3ff98c2023994700129d539cd61734b94951f2ebe51eac18`.
The run made zero external provider dispatches; IDE billing is unobserved.

The frozen original checker (`0801d637…`) first hit an outer 180-second timeout
during the owning controls. Its per-command allowance is 240 seconds. This
unavailable check consumed evaluation one; it is not an assertion failure or
an accepted original-task result. Once-only AutoP/learning recorded the already
applied context/input repairs and this deadline mismatch without creating
duplicate guidance. Its parent record remains BLOCKED/OPEN_RESIDUAL, with
`REVIEW_PENDING` learning status and 29 observations. Its final legacy-host
diagnostic is 24 HOLD, nine BLOCKED and two PASS, including actual prompt
transport verification. Those old-profile outcomes were not relabeled.

Reporting-only publication finalized that parent at
`_ic/woland/runs/6f461d8c65af483e9096fd9a6200ac36-a2dcfdf87236` in the primary
checkout. Its summary retains the exact saved source history and UTS has 33
unique, ordered events with blocked status. All five content hashes match the
canonical bundle receipt. State SHA-256 remains
`d4294df5f3822427a5afae9fedc3f4143b3778515f675eb307a6f2eb5c4f9c19`.
Working-view hashes differ from canonical hashes because their source references
point to the adjacent state rather than `summary.json#/source_history`.

One public continuation preserved that parent and the same episode ledger,
evaluation ceiling and already-recorded learning. Its second evaluation used
the existing 300-second outer allowance and returned an actual checker exit 1:
the Python batch reached its frozen internal 240-second timeout. It returned
no assertion summary; the Rust command was not reached. No checker source,
test selection, gate limit or budget was changed to obtain a PASS, and no third
evaluation was attempted. Aggregate verification, including the five-checkpoint
path, remains unverified within that bound; full original-task acceptance is
**not established** by this run.

The focused owning batches passed all eight context-projection cases and all
41 gate-input cases, including actual native execution, with selected historical
compatibility controls. These are separate observations from the timed-out
aggregate. The candidate native executable built successfully; no completed
Rust test-suite result is claimed here. The epic manifest audit covers 32 epics
and passed after removing the active HoTT goals. GitHub's three CI jobs did not
start because account payments/spending limits prevented execution; their
failure labels are not assertion results.

The continuation ended honestly through the existing required-unavailability
handoff, digestion, final diagnostics and sealed DDC readback. It retains 34
observations, both evaluation episodes, the same 21 IDE captures and exactly
one learner. No repair was invented from a timeout. Its literal final state is
BLOCKED/OPEN_RESIDUAL with no pending action, SHA-256
`5adf551686ce95dc79500c7c422378de2bf1317dad628bbc619528530aea4698`.
The parent remains unchanged. The existing Python callback guide now saves
every custom checkpoint with `save_teamwork_state`, keeping UNS/UTS automatic
instead of replacing persistence with an in-memory-only callback.

Reporting-only publication finalized the child at
`_ic/woland/runs/6f461d8c65af483e9096fd9a6200ac36-59c8e5a62d35`.
Its canonical summary equals the final saved source history; all five content
hashes match, and UTS has 38 unique ordered events with blocked status.
Publication changed neither parent nor child state and dispatched no task,
model, check or learning action.
