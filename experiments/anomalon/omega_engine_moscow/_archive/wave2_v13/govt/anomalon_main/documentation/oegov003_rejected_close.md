# Closing a rejected council proposal

AuthorityEffect: None.

A configured session whose authenticated vote has quorum but does not support
the motion can now close with status `REJECTED`. Previously, approval
finalization refused that outcome and left the session open. The new explicit
command preserves the rejected vote and its receipt without creating a decree
or a Blackrod veto reason.

## Public command and result

`POST /api/councils/meetings/{session_id}/rejection` (also available as
`/rejection?session_id=...`) requires the operator credential and exactly:

```json
{
  "context_digest": "<frozen context SHA256>",
  "motion_text": "<exact motion text>",
  "request_id": "<caller retry identifier>"
}
```

The existing unit of work serializes the command. Before the first close, the
canonical verifier reconstructs the vote, checks the supplied context and exact
motion, and authenticates every ballot against current host grants. Only the
derived `REJECTED` outcome closes; `NO_QUORUM` and `SUPPORTED_PROPOSAL` refuse
with `REJECTED_PROPOSAL_REQUIRED`. Approval finalization keeps its existing
behavior. No claim-discipline audit or caller-supplied rejection reason is used.

The response and historical decision read include `rejection.receipt_digest`
for this terminal state and `decree: null`. The existing receipt binds the
session, frozen context, exact signed ballots, derived outcome and
`authority_effect: None`. The web view shows "Proposal rejected and closed"
with that receipt, retaining the exact motion, recorded ballots and supplied
observations. An active vote with outcome `REJECTED` is still displayed as open.
Historical configured sessions with missing motion text can close when supplied
text matches the frozen digest; that operation leaves the historical text field
unknown rather than backfilling it.

## Custody and retry rules

The existing `finalization_request_json` column stores a strict
`oegov-finalization-request-v2` envelope with kind `CLOSE_REJECTED`, request ID,
command digest and decision receipt digest. The command digest binds its
version/kind, request ID, session ID, supplied context, exact motion digest and
decision receipt. Existing approval/veto records keep the v1 format.

Loading or saving a rejected terminal requires matching typed metadata, a
reconstructed rejected outcome and receipt, valid session/council scope, and no
decree or veto reason. Missing, inconsistent, duplicate-key or transplanted
metadata refuses. These checks detect inconsistent stored content; a coherent
rewrite of trusted local storage is outside this structural custody boundary.

The same key, context and motion returns the original historical result without
grant authentication, audit, save or new observation sequence. A changed command
under the same key conflicts; a different key or terminal operation refuses.
Operator authentication still precedes every request. A refused first attempt
or rolled-back transaction consumes no durable key.

New votes, observations, vetoes and approval/rejection transitions cannot reopen
the rejected session. A matching previously recorded observation request can
still replay unchanged. Historical reads and exact close retries survive later
grant expiry or revocation; they do not renew authorization. The existing
`/verification` endpoint remains approval-only and refuses this state with
`FINALIZED_PROPOSAL_REQUIRED`.

This slice supplies a durable rejected close. It does not implement unfinished
agenda closure, attendance, amendments, appeals, action assignments, general
stale-writer compare-and-swap, or action authority.

## Targeted evidence

The new `tests/integration/test_council_rejected_finalization.py` controls the
public command, restart, current-grant checks, terminal guards, independent
receipt/command hashing, no-write retries/refusals, rollback and corruption.
Adjacent approval retry and proposal verification tests protect their existing
semantics. The named browser test file covers terminal rejection rendering.
Executed against base `096551f4f98d9e801d95acfa84fe85deaf309b70` on
2026-10-11: the two adjacent files `test_council_finalization_retries.py` and
`test_council_proposal_verification.py` passed 51 cases with Python 3.12.10,
`py -3.12 -m pytest -o addopts= -q` and an external scratch `--basetemp`.
The named `node --test omega_engine_governance/tests/frontend/council_decisions.test.cjs`
command passed 24 cases under Node 25.3.0 after one new terminal-display control
failed against the old renderer (23 passed, one failed).

Loading the exact base API module from Git into memory, using the current
fixture/dependencies, preserved the successful three-seat setup and two-NAY
ballot submission but failed the new rejection route assertion with HTTP 404.
This is a route-level baseline control, not a full detached-base test run.

The new rejection integration file passed its initial 43 cases. Three added
controls (retained ballot-proof corruption, missing retry key and caller outcome)
then passed in a narrow run with the previous 43 deselected. All 46 unique cases
were exercised successfully; this was not a repeated full-file run after the
additions. Changed Python passed Ruff 0.14.13 `F,I,C901` checks.

An in-memory mutation substituted a permissive authenticator at the workflow's
canonical-verifier call. The revoked-grant first-close control failed: it
received a closed rejection with HTTP 200 instead of the required HTTP 403.
That run exited 1 and confirmed unchanged workflow source bytes. A fresh normal
process passed the same control, exit 0. This mutation tests current-grant
enforcement, not any external authentication or action authority.

Independent Codex backend and full-slice reviews found no remaining actionable
issues. No native build, live provider, full canonical CI or hosted check
dispatch was used.
