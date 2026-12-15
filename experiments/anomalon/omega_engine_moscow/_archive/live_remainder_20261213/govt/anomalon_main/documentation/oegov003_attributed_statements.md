# OEGOV003: attributed council statements and replies

AuthorityEffect: None.

Base: `802d02c3e9ca0f9eb892241a5b9fc3fe710adec8`.

The existing council API now admits signed statements by a configured principal
for a seat in the frozen session roster. EVIDENCE, QUESTION, OPPOSITION and REPLY
remain speech. Observer, Blackrod and recused seats may contribute without
acquiring votes or contributing to quorum. Existing operator-supplied fictional
attributions and attendance reports retain their separate unverified labels.

## Signed input and admission

Both `/{session_id}/statements` and `/statements?session_id=...` accept the exact
thirteen fields of `oegov-council-statement-v1`: schema, session ID, context
digest, principal ID, seat ID, grant ID, expected storage revision, request ID,
kind, text, evidence digest, reply-to request ID and signature. The two nullable
fields are explicit. HMAC-SHA256 signs the canonical twelve-field payload
without signature; the retained SHA-256 statement digest covers all thirteen
fields. Canonical bytes use the existing sorted, compact, ASCII-escaped council
JSON encoding. Unknown fields and coercions refuse.

Text is nonblank valid UTF-8, capped at 8,192 bytes, with original Unicode and
line endings preserved. EVIDENCE requires a citation digest; other kinds may
include one. A supplied digest is not a verification of the cited evidence or
the statement's truth. REPLY requires the request ID of an earlier statement in
this same ledger; other kinds omit the link by sending null. Request IDs are
statement identities and cannot be rebound.

The host supplies dedicated `StatementGrant` credentials scoped to principal,
seat, session and full frozen context, with an expiry and protected key. This
exact grant type and signing schema are separate from voting and action-owner
credentials. There is no HTTP key/grant mint. Missing configuration, unknown or
revoked grants, expiry at the deadline, mismatched scope and invalid signatures
refuse before persistence. Bad host clocks return a typed unavailable result.
HMAC establishes configured credential possession at admission, not legal
identity or third-party nonrepudiation.

The authenticator holds its process-local revocation lock through the existing
unit of work's commit or rollback. That orders revocation with admission for
this instance; it is not a distributed revocation guarantee. The host remains
responsible for durable grant provisioning and revocation across restarts.

## Durable record and replay

Fresh statements are allowed only while CONVENED or DELIBERATING. Admission
appends to the existing session aggregate through its storage-revision compare
and swap. No vote, attendance report, decree, effect or outgoing action intent
is created. The returned revision is adopted only after commit.

The additive nullable `statements_json` column stores an
`oegov-council-statements-v1` envelope with exact session/context pins and ordered
records `{sequence, statement, statement_digest}`. The maximum is 256 entries.
Sequences are contiguous, admission revisions strictly increase below the
loaded/provisional session revision, and every reply points backward. This
orders the statement ledger; it does not invent a combined ordering with older
operator observation lists. Fresh follow-up children have no inherited
statements. NULL migration yields no invented speech.

Load and exact retry validate canonical bytes, digests, scope, sequence, reply
links and revision bounds for the full retained ledger. Historical statements
are not reauthenticated with today's credentials. An exact retry returns the
current record before fresh status, capacity or credential checks, including
after closure or revocation. Changed reuse conflicts. Stale writes and failures
at persistence or commit preserve the previous rows. This trusts configured
storage: consistent privileged replacement or deletion of a nullable ledger is
not independently disproved by local hashes.

The public view labels attribution as authenticated at admission, current
grants as not rechecked, and legal identity as unverified. The browser renders
exact text, reply IDs, principal/seat and retained pins through literal text
sinks. If an admission revision is outside the browser's exact integer range,
it identifies that limit and omits the parsed signed JSON rather than presenting
a possibly rounded payload as exact. These statements are outside the existing decision receipt and native
fixture input; later procedure/envelope work must bind selected dissent there.
This slice adds public admission and retrieval, not a browser signing utility,
attendance proof, provider-generated participation or execution authority.

## Targeted verification

The real configured SQLite meeting's first independently signed public POST
returned 404 instead of the required 200 (one failed, 3.84s). Browser display
controls also failed before implementation (three failed, 104.9271ms). After
display changes, all three new display controls and three adjacent action-review
display cases passed together (114.1723ms).

An additional browser control caught rounded signed JSON at an unsafe revision
(one failed, 99.0981ms). After the display guard, all four statement display
cases passed (163.1053ms). These are DOM/transport fixture checks, not signature
verification in the browser.

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_council_attributed_statements.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-attributed-statements-green-20261011 --tb=short
```

All 59 integration cases passed (18.01s). The independent fixtures sign exact
wire payloads and compare canonical stored bytes and full decision-receipt
oracles against real SQLite and public path/query requests. Controls cover all
statement kinds, observer/recused attribution without votes, backward replies,
scope/signature/expiry/revocation failures, absent authentication, historical
retry after closure, operator authentication before parsing, stale writers,
post-write rollback, actual commit-versus-revocation ordering, canonical and
rehashed semantic corruption, transplantation, nullable migration, the 8,192
UTF-8 byte boundary and 256 real workflow admissions followed by cap refusal
and unchanged replay. No fixture repairs were needed after this run.

The existing positive voted follow-up path also passed with the new column and
empty-statement child guard (one passed, 3.29s). This is a targeted compatibility
check, not a full regression claim.

The decisive mutation removed only the loaded authenticator's HMAC comparison.
The invalid-signature public control then admitted a statement with status 200
instead of 403 (one failed, 3.55s). The same control passed in a fresh original
process (3.63s). Production bytes were unchanged throughout; authenticator
SHA-256: `2699dbae6d8729bafccfda83b7ece8d1de9d4e4f3aaa0aa04866083d243bb5ab`.

Two Codex agents independently reviewed nonauthored production code and tests
and found no remaining actionable issues. Scoped Ruff, JavaScript syntax and
`git diff --check` passed. No full canonical CI, hosted workflow dispatch or paid
provider was run. OEGOV003 and the overall OEGOV program remain incomplete.
