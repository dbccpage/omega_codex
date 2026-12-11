# OEGOV003: proposal evidence at consumption

AuthorityEffect: None.

The canonical decision verifier is now shared by finalization and a read-only
consumer route. A status label, a self-consistent receipt hash, or a legacy tally
does not establish authenticated proposal support.

## Stored proposal recheck

`POST /api/councils/meetings/verification?session_id={id}` accepts exactly
`{"context_digest": "<expected 64-character lowercase SHA-256>"}` with the existing
operator bearer credential. A path alias `/{id}/verification` is also supported.
The consumer supplies the context it intends to use; the request cannot provide
an authenticator, grants, policy, or a claimed verification result.

The workflow loads the stored record and requires a finalized proposal. It
compares the expected context, validates motion bytes, reconstructs canonical
decision arithmetic and ballot eligibility, checks every ballot's session scope,
and authenticates every ballot against the host's current grants. Finally it
recomputes the decree receipt and requires supported proposal status. It returns
the session/context/receipt digests, `SUPPORTED_PROPOSAL`, and
`authority_effect: "None"`. It does not update the row, timestamps, or history.

The same `verify_bound_council_decision` function is used before ordinary
finalization. That function returns the canonical decision with its derived
outcome; its caller still has to require support and, for a finalized record,
validate the decree. Blackrod's existing finalization check remains in place.

Expired, revoked, absent, or invalid grants refuse a new consumption check with
403. They do not erase an earlier finalized proposal: the historical GET route
still reads it, without promising that its old grants remain usable. A different
expected context or an unfinalized session refuses with 409. Authentication runs
before parsing/storage, and responses use the existing sanitized error/no-store
contract. A database writer who recomputes a receipt after forging a ballot still
cannot pass current signature verification.

This response describes the check at request time, not a transferable credential,
execution permission, live grant lease, or proof of historical Blackrod execution.
Trusted storage and host configuration remain assumptions. Native consumption
is not implemented by this Python response; native consumers must implement their
own bound evidence check instead of accepting a supplied verified flag.

## Legacy bridge migration

`assess_advisory_council_votes` retains legacy custom threshold calculations with
explicit `advisory_only=True` and `authority_effect="None"`. These custom
thresholds are not the standard weighted policy. The legacy tally and assessment
use the same participating-vote denominator, including abstentions.
Explicit rational thresholds compare vote shares exactly; float thresholds keep
the legacy float-ratio comparison for compatibility. The canonical standard
decision continues to use exact weighted arithmetic exclusively.

`verify_council_resolution` no longer treats a legacy `APPROVED` or `RATIFIED`
object as verified: it returns false for those evidence-incomplete records.
Non-None authority still refuses. Primitive callers must explicitly migrate to
the advisory assessment; they cannot use a diagnostic calculation as a canonical
verification result. Canonical decisions use the existing deliberation workflow
and the shared verifier above. No roster or authentication evidence is invented
for old records.

## Targeted local evidence

The consumer-verification, existing workflow, and existing HTTP test files passed
113 tests in one scoped batch. Controls include current-grant expiry/revocation,
context and motion substitution, mixed-session evidence, and a forged signature
whose receipt was recomputed to remain structurally consistent. Successful and
refused verification preserve the stored row exactly.

An in-memory bypass of the shared authentication call caused all three selected
controls to fail: SQLite and memory finalization accepted a revoked grant, and
the HTTP consumer accepted the forged ballot. A fresh unmodified process passed
all three. No source file was modified by that mutation. This establishes that
both production paths consume the shared authentication check, within these
finite controls; it is not native admission or a deployment qualification.

The legacy bridge and two affected controller files passed 54 targeted tests.
Independent review found a rational-equality regression; the exact two-thirds
control failed before repair and passed afterward, alongside existing float
threshold controls. Changed-file F/I/C901 lint passed except the two pre-existing
I001 import-formatting blocks in `swarm_control/__init__.py`, independently
reproduced at the base. That large export module changes only by two added lines;
its F/C901 checks pass. Diff checks pass. Full canonical CI, hosted checks and live
providers were not run.
