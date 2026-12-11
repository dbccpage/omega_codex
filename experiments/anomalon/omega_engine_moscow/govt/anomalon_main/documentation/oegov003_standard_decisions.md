# OEGOV003: configured standard proposal decisions

AuthorityEffect: None.

This first implementation slice uses the existing `CouncilDeliberationWorkflow`,
`DeliberationSession`, and SQLite unit of work. It closes the workflow's ability to
ratify an all-negative ballot using caller `passed=True`. It does not complete
OEGOV003 milestone 1 or ratify a policy for deployment.

## Explicit policy

The caller must select `standard-proposal-v1` before voting and supply a frozen
`DecisionContext`. The context binds the council, roster revision and exact seat
weights, recusals, motion ID/revision/content digest, and evidence/contract
digests. The context digest also includes the versioned policy semantics.

| Quantity | Rule |
| --- | --- |
| Seated weight E | Sum of all voting seats, including recused/unavailable seats |
| Participating weight P | Weight of unique eligible seats with accepted ballots |
| Quorum | `2 * P > E` |
| Affirmative weight Y | Weight of participating AYE seats only |
| Approval | Quorum and `2 * Y > P`; ties reject |
| Abstention | Counts toward P, contributes nothing to Y |
| Recusal | Cannot cast; does not reduce E |
| Observers and Blackrod | Zero weight and cannot cast |

Arithmetic uses `Fraction`, never floats or rounded `0.66`. The topology's
standard attendance rule is reused. The affirmative denominator and conservative
recusal treatment are explicit choices for this configured proposal profile;
they are not claimed to be settled doctrine. Structural and emergency policies
are refused rather than mapped to this profile.

## Host integration and trust

1. Construct `DecisionContext` with immutable `CouncilSeat` values and explicit
   `STANDARD_POLICY`. The motion digest is SHA-256 of the exact proposed decree's
   UTF-8 bytes. Evidence/contract digests identify caller-supplied references;
   this slice does not resolve or attest their contents.
2. Provision `SeatGrant` values through trusted host configuration, scoped to a
   principal, seat, session ID and context digest. Each grant has an aware expiry
   timestamp and a secret key of at least 32 bytes. Provision independent random
   keys securely; the deterministic credentials in tests are fixtures only.
3. Inject `ConfiguredVoteAuthenticator` into the existing workflow. Missing
   authentication configuration refuses admission and ratification. There is no
   accept-all verifier, request-supplied grant or default credential.
4. Sign the `SignedBallot.signing_payload()` canonical JSON with HMAC-SHA256 using
   the configured key. The exact choice, principal, grant, seat, context and
   session are all signed. Submit an immutable tuple to `record_votes`.
5. Call `ratify_decree` with the unchanged motion text. Every persisted ballot is
   authenticated again, including grant scope, current expiry and revocation.
   A grant revoked or expired between voting and decision therefore blocks the
   decision. `passed=False` remains a caller refusal; `True` cannot supply approval.

HMAC establishes possession of a host-provisioned symmetric credential, not
legal identity, independent nonrepudiation or a fictional speaker's authority.
The host owns key custody, clock correctness, grant provenance and durable
revocation configuration. The adapter's `revoke()` set lasts for that instance;
on restart the host must omit/revoke those grants again. Grant secrets are never
stored in session JSON. Trusted host configuration and storage remain assumed.
Recomputed hashes are internal consistency checks, not proof against an attacker
who controls both the database and trusted configuration.

## Persistence and compatibility

The nullable `decision_json` column is added to existing `council_sessions` tables
without rewriting legacy rows. A versioned envelope preserves context and signed
ballots. On reload, the codec checks context binding and session/council scope;
resolved decrees must match the exact motion, derived outcome and decision receipt.
Ratification additionally rechecks signatures through the configured verifier.

Conflicting session-ID reuse, whitespace aliases, duplicate/replacement ballots,
and changes after resolution/veto refuse. Entire batches are checked before any
mutation. SQLite workflow reads and writes share its existing immediate
transaction; the in-memory store copies aggregates at its boundary.

Historical context-free rows remain readable, but cannot ratify through this
workflow. Existing raw aggregate calls remain a legacy/advisory interface;
configured aggregates reject raw boolean voting and inconsistent decrees.
The legacy bridge and advisory meeting runner remain separate from this path;
the follow-up [decision HTTP adapter](oegov003_decision_http.md) exposes configured
sessions. The advisory runner must not be cited as an authenticated decision consumer. This slice adds
no execution license, native capability, provider run, memory completeness,
concurrent in-memory transaction guarantee or deployment approval.

## Validation record

Base: `4d207641277ef3d3af16e11aafb411ada1ee10ed` (includes merged PR #715).

The pre-change production workflow accepted three negative votes and ratified
with `passed=True`; a regression requiring refusal failed with `DID NOT RAISE`.
The new independent table fixes E=4, weights A=2/B=1/C=1 and explicitly covers
quorum equality, positive support, abstention, ties, all-negative and all-abstain
ballots through both actual store adapters and the production workflow.

The focused suite also covers forged/expired/revoked credentials, wrong scope,
observer/foreign seats, batch atomicity, immutable context, changed motion,
reopening SQLite, additive migration, and persisted vote/decree tampering.
Independent review found and reproduced missing stored-signature revalidation
and decree-envelope checks; both were repaired and independently replayed.

Scoped commands (Python 3.12, writable external `--basetemp`):

```text
python -m pytest omega_engine_governance/tests/integration/test_council_deliberation_blackrod_workflow.py omega_engine_governance/tests/unit/test_council_decision_inputs.py
python -m pytest omega_engine_governance/tests/unit/test_sqlite_repositories.py omega_engine_governance/tests/unit/test_governance_bounded_contexts.py
```

Scoped results: 95 decision/input tests and 13 existing repository/aggregate
tests passed. Bypassing the production approval predicate made both all-negative
workflow controls fail (`DID NOT RAISE`); bypassing eligibility made all six
foreign/observer/Blackrod controls fail. After exact-byte restoration, all 20
affected table/admission controls passed. The restored `decision.py` SHA-256 was
`03b62d7aeef83ec27f6f1dcf1095e6c3e1bceafb9c2d789ba97c6c460e2499e3`.
Two independent Codex reviewers completed source review and narrow actual-SQLite
probes with no remaining actionable findings in this bounded slice.

No full-suite, canonical-CI, hosted-check, live-provider or deployment result is
implied by these focused checks. The shared SQLite unit of work's pre-existing
`_apply_schema` complexity is 11; this change adds only a migration-map entry and
does not alter that method.
