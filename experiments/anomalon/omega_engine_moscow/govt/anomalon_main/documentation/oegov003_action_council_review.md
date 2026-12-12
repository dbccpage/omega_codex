# OEGOV003: separately voted council review of action evidence

AuthorityEffect: None.

Base: `8b74a73860258da2837dfd39d912deffb4b0285b`.

An accepted action with retained downstream result evidence can now retain a
separate council decision to CLOSE or DEFER that action. The service loads an
actual resolved, supported proceeding from the existing session store and
captures its complete context, signed ballots, exact motion, finalization
identity and decision receipt. Caller-supplied disposition text without that
decision cannot establish a review.

## What the reviewing council votes on

The review must be a different session of the same council, contract and decision
policy. Its fresh roster and voting grants come from the existing configured
meeting path. No ballot in the review may use the accepting action owner's
configured principal ID. This is a principal-conflict check, not a claim about
legal human identity or independent people behind credentials. Cross-council
review requires the later route/edge work and is refused here.

The motion is exactly the council canonical JSON (sorted compact keys,
ASCII-escaped values, UTF-8) for:

```text
{
  "schema": "oegov-action-review-motion-v1",
  "source_session_id": <original session>,
  "source_context_digest": <original frozen context>,
  "source_receipt_digest": <original decision receipt>,
  "action_id": <accepted action>,
  "proposal_command_digest": <exact proposal>,
  "owner_response_digest": <retained acceptance>,
  "attempt_record_digest": <selected retained observation>,
  "previous_review_digest": <previous review or null>,
  "disposition": "CLOSE" or "DEFER",
  "reason": <exact nonblank text, at most 4096 UTF-8 bytes>
}
```

The review context's evidence digest must equal the attempt record digest. Both
the frozen motion digest and finalized decree bind these exact motion bytes.
The host can prepare them with `action_review_motion_payload`; its review-session
pointer fields are deliberately outside the motion so it can be prepared before
the new proceeding exists. That helper grants no authority. The existing public
configured start, vote and finalize operations produce the review decision.

CLOSE requires an `OBSERVED_QUEUED_CANCELLATION` result. DEFER can retain an
unconfirmed result while leaving the action available for another observation
and review. Institutional closure does not prove arbitrary proposed work was
fulfilled, authorize another effect, or establish acceptance before the earlier
external effect. Raising a linked follow-up motion remains subsequent work.

## Retention, chronology and replay

`POST /api/councils/meetings/{session_id}/action-reviews` and its query alias take
the local `request_id`, `expected_storage_revision`, `context_digest`, plus nine
command fields: `action_id`, `attempt_record_digest`, `disposition`, `reason`,
`previous_review_digest`, `review_session_id`, `review_context_digest`,
`review_receipt_digest`, and `expected_review_revision`. The predecessor is
explicitly null for the first review of an action. Digests are lowercase SHA-256
hex; revisions are exact positive integers within SQLite's signed bound.

The operator bearer is checked before parsing or storage. In one existing unit
of work, the workflow validates the original history and command, loads the
reviewing session with its exact context/receipt/revision pins, captures the
typed snapshot, and appends the review under source revision CAS. The original
decision, proposal, owner response, attempts, reviewing session, task store and
outbox are not rewritten by the review operation. There is no effect port.

At most 128 immutable reviews are retained per source session. Local request IDs
and reviewing session IDs are unique. Each action's predecessor must be its
latest retained review. The reviewed attempt must be the latest for that action
at the review's expected source revision, rather than the latest at retrieval:
a subsequent observation after DEFER cannot invalidate the earlier review.
Expected revisions strictly increase within the review history.

CLOSE prevents later fresh reviews and observations for that action. Validation
also refuses a retained history containing a post-closure observation or review.
Exact historical request replay is checked before fresh revision, capacity and
closure gates, after validating the complete retained history. It returns the
current source record without loading the reviewing session or renewing grants.

The additive nullable `action_reviews_json` column uses
`oegov-action-reviews-v1`, source session/context and entries. Command hashes bind
`oegov-action-review-command-v1`, source session/context, local request/revision
and all nine command fields. Record hashes bind `oegov-action-review-record-v1`,
source session/context and every payload field except the record digest itself.
The retained snapshot includes all signed ballots and recomputable decision and
finalization digests. Load/save reject noncanonical bytes, duplicate or unknown
fields, inconsistent pins, invalid decisions and broken chronology.

These are historical records from trusted configured storage. They do not
reauthenticate current grants, prove an administrator did not replace a whole
consistent history, or prove that a nullable ledger was never deleted. No new
external witness or policy-admission authority is introduced.

The view exposes `action_reviews` with `RETAINED_COUNCIL_DECISION` provenance and
AuthorityEffect None. Original proposal status and execution fields retain their
meaning; reviewed proposals additionally expose CLOSED or DEFERRED and the
review record digest. The browser renders the exact retained review as text,
keeps council disposition distinct from observed execution, prevents fresh
captures after closure, and permits old owner/attempt retries when only the
joined review projection changed. Review submission controls remain subsequent
browser work; this slice supplies the public API and retained display.

## Targeted verification

The independent HTTP fixture created an accepted action, performed a real queued
cancellation and capture, then created, voted and finalized a separate configured
review meeting. The missing review endpoint returned 404 (one failed, exit 1).

The new integration file has 48 passing cases across scoped runs: initially 45
passed and three failed (26.58s), then the three corrected fixture cases passed
(3.64s). Those fixture corrections reconstructed full signed ballot bytes rather
than assuming the public summary exposed signatures, and supplied the empty vote
authenticator required by host configuration while forbidding its use. They were
not production defects. Controls cover real separate decisions, source and
receipt pins, mismatched voted motion, principal conflict, DEFER continuation,
closure/replay, rollback, additive migration and rehashed semantic corruption.

A direct lone-surrogate reason produced an actual `UnicodeEncodeError` before
the domain fix (one failed, 2.00s); it now yields `INVALID_ACTION_REVIEW`. The
public HTTP parser already refused that escaped JSON string with 422; its
initial 409 expectation was a test-oracle correction, not a production failure.

Targeted browser evidence covers 53 distinct cases: the action-attempt form's
27 cases (315.2825ms), review/attempt rendering's seven cases (90.8969ms), and 19
adjacent owner-response cases (113.9002ms). New controls first failed for missing
review rendering, fresh capture after closure, and exact historical retries
whose joined projection advanced from DEFERRED to CLOSED. Review also found
missing history incorrectly described as NOT_RECORDED; a new assertion failed
before the fix (one failed, 96.6043ms). Known empty history remains NOT_RECORDED;
missing history now remains unknown. Existing positive fixtures explicitly
represent known empty history.

The decisive mutation replaced only the exact-motion predicate in the loaded
`_validate_snapshot` function, leaving production bytes unchanged. The real
HTTP control with a supported vote to DEFER then incorrectly retained CLOSE
(200 instead of 409; one failed, 2.16s). The same control in a fresh unmodified
process passed (one passed, 2.14s). The checked domain source SHA-256 was
`31dc32dd005ea9d2342c9192683f3d7eb07af2365e6bd362758a7caf4498d539`.

Two Codex agents independently reviewed nonauthored production and test surfaces.
The browser findings above and typed Unicode refusal were addressed. Scoped Ruff
F/I/C901 (maximum complexity 10; F/I for the existing migration unit of work) and
`git diff --check` passed. These are local targeted results only; no full canonical
CI, hosted workflow or live provider run was performed. This slice does not
complete OEGOV003 or the other frozen OEGOV epics.
