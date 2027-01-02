# Native action-set observation planning v2

Status: locally implemented and tested, 2026-10-31. AuthorityEffect: None.
The existing raw-pair/query and distinct-image paths retain their prior contracts and
refusal behavior. This addition does not claim future-operation preservation.

## Build and call

```powershell
cargo build --manifest-path omega_engine/crates_rs/omega_wdp_action_host/Cargo.toml --locked --offline
cargo test --manifest-path omega_engine/crates_rs/omega_wdp_action_host/Cargo.toml --locked --offline
.venv/Scripts/python.exe -B -m unittest omega_engine_cognitive_operations.tests.test_action_observation_native -v
```

The focused host compiles the canonical `omega_wdp/src/action_observation.rs` source
by path. That module is also exported by omega_wdp. The full engine dependency graph
was not rebuilt. Cargo.lock is retained. The default executable suffix follows the platform. OMEGA_WDP_ACTION_HOST may
select an explicit binary; there is no implicit compilation.

The integration test class explicitly builds the focused host with the retained
lockfile before exercising the caller, including on clean checkouts. It selects
that build for its tests and fails if Cargo fails or times out. This setup is
confined to the tests; runtime adapters still refuse a missing executable.

Caller: `plan_observation_budget(ActionObservationRequest(payload), WdpObservationBudgetAdapter())`.
The adapter calls `WdpObservationPlanner.plan_actions`, which invokes native solve
and then native check as separate process calls. Only the native owner solves.
The checker replays every submitted Bellman row without invoking solve or replacing
a certificate. Shared CheckReceipt and WdpReceiptIssuer provide checking and custody.

## Request and outcomes

Schema `institution-witness-decision/v2`:
states (1–12 unique labels); permitted_actions (total state-to-string-list map);
instruments (at most 10, each a positive integer cost and total outcome map);
observation_budget; compute_limit; nonempty context (string map).

Costs are integers up to 1,000,000,000. This bounded integer slice does not coerce
fractional legacy prices. Compute admission charges 2^state_count * max(instrument_count,1) subset/instrument
slots, capped at 1,000,000. These declared units exclude string/set/serialization
work and are not a CPU bound. The observation budget is separate; native process
timeout is an additional execution boundary.

The certificate has complete subset rows, a canonical request digest and one of
certified_actionable, unresolved_budget, or impossible_witness_family. Empty state
input returns inconsistent_evidence_or_model; resource exhaustion returns a refusal,
never mathematical impossibility. Zero-instrument common-action cases cost zero.

The full request binds context, including any caller-supplied model/snapshot/policy
references. The host does not authenticate those references or observe reality.
Native outputs and custody receipts grant no permission to act. They must feed a
separate admitted institutional evaluation and mandate.

The adapter checks owner and host source hashes embedded at compilation. This catches
stale local builds, not an adversarial executable impersonating the trusted host.

## Validation boundaries

Focused Rust tests, real cognitive-caller tests, and legacy P4/wave2 tests pass.
The broader wave1 test for bounded routing damage could not execute because its
separate evaluate_wdp_functionals binary is absent. This change does not install
that unrelated binary or claim a full-engine suite pass.

The synthetic triple yields cost 1 for a common permitted action and cost 11 for
identity actions. Tests also cover zero cost, impossible menus, resource bounds,
changed context, tampered certificates, stale/missing native executables and a
16-case two-state closed-form comparison.

## Review fixes and exact scope

The native check response binds the request and certificate digests. A LOSS receipt
sets initial_stalled only when no instrument strictly refines the initial belief;
impossible tasks may still admit observations. The wrapper rejects malformed,
nonfinite, duplicate-field and unbound replies. Native request maps reject duplicate
keys. Malformed action payloads and empty legacy requests return typed refusals.

Review validation: 6 native Rust tests and 27 focused caller/legacy Python tests.
The newest run is retained in action_host/evidence/review. Earlier receipts remain
historical. No deployment of the complete institutional ledger or hosted CI is claimed.

## Extension: institution kernel and forces

The finite institution kernel (`omega_wdp::institution`) and the ten forces of
`institution-forces/v1` are a sibling of this contract. They are documented in
`INSTITUTION_FORCES_V1.md`. This file, `action_observation.rs` and the host are
unchanged; `institution_from_witness_request` reads the instruments of a v2 request as
institution members.
