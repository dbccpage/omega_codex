# OEGOV003: council action-review browser controls

AuthorityEffect: None.

Base: `3f7be53250304c86099fae0008b5914f57f8b173`.

The retained meeting view supplies an operator form for recording an already
finalized council review of an accepted action. The selected action, latest
retained attempt and prior review come from the loaded source record. The
operator supplies a request ID, CLOSE or DEFER, exact reason, and the reviewing
session's ID, context digest, decision receipt and storage revision.

Before those reviewing-session pins exist, the form displays the exact canonical
review motion and evidence digest for use in the existing configured-meeting
flow. The motion uses sorted compact JSON with ASCII escaping, matching the
domain's canonical bytes. It binds the original session/context/decision,
proposal, acceptance, attempt, predecessor, disposition and reason. Preparing or
displaying a motion does not create a meeting, cast votes or issue credentials.

The form posts the existing twelve-field action-review command. The server
remains responsible for loading the separate supported decision and validating
its votes, source bindings, principal conflict, chronology and revision CAS.
Client checks correlate the retained response with the exact source and request;
they do not authenticate signatures or replace server admission.

The retained review snapshot must also satisfy the visible standard policy:
strictly more than half the seated voter weight participates, and strictly more
than half the participating weight is AYE. Reduced BigInt rational sums preserve
exactness, including ABSTAIN participation and recused seats in the electorate.
Distinct eligible seats may share a configured non-owner principal; duplicate
seats and accepting-owner ballots remain invalid. This checks structural
consistency of the returned record, not the authenticity of its signatures.

Historical retries reuse the retained command's attempt, predecessor, exact
reason and original expected source revision. They may remain available after
later captures and reviews, closure, or the history/browser revision limit.
Fresh requests require current eligible evidence and refuse closure, exhausted
capacity or an unsafe successor revision. A historical API reason containing CR
or CRLF must retain its original bytes even though textareas display normalized
newlines.

Once submission begins, the serialized request is retained for an uncertain
response. A retry uses those same bytes and a fresh operator credential. A newer
meeting load invalidates older completions and drops the previous form binding.
Credentials are cleared on submission and are not placed in browser storage.

Institutional CLOSE remains bounded by the recorded queued-cancellation result;
it does not establish fulfillment of arbitrary proposed work or grant another
effect. This slice changes browser controls only. Follow-up motion linkage,
cross-council review and the remaining OEGOV003 procedure work remain open.

## Targeted verification

An independent test first called the actual public view binder and submitted
through the intended form. Its missing submit handler failed (one failed,
108.2186ms), establishing the missing browser path.

The final focused command was:

```text
node --test omega_engine_governance/tests/frontend/council_action_review_form.test.cjs
```

All 30 cases passed (383.1194ms, exit 0). The independent fixtures reconstruct the
source/attempt/review DTOs, canonical motion bytes, snapshot and request pins;
the harness drives the actual binder and form events. Coverage includes both
dispositions, preview before reviewing-session pins exist, two-action selection,
UTF-8 and scalar boundaries, original-byte retry after uncertain transport,
foreign acknowledgments, stale completions, historical CRLF/CR, capacity and the
last safe browser revision. This is browser DOM/transport-harness evidence; the
fixtures do not establish a fresh backend, native effect or live-provider run.

The first file run had 23 passes and one test-oracle failure (267.9629ms): a test
looked for the old motion preview after confirmed success cleared the form.
Checking that preview before submission fixed the oracle. Code review also
removed an unintended principal-uniqueness restriction; a positive two-seat,
shared-principal characterization now passes. Neither correction is claimed as
a previously failing production test.

An independent reviewer then found a real acknowledgment gap: merely seeing an
AYE allowed a tie or an inquorate snapshot to be displayed as a retained review.
The actual binder admitted three invalid tables before the repair: equal AYE/NAY,
half participation with an unvoted seat, and half participation with a recused
seat (three failed, two fractional positive tables passed; 122.5908ms). After
the exact rational check, all five tables passed (99.9874ms), followed by the
final 30-case run above.

Forty-nine adjacent browser cases also passed (305.5814ms) across the existing
attempt form, owner-response form and review display files. That run preceded
the isolated new-review arithmetic repair; those adjacent implementations were
unchanged by the repair. Two Codex agents reviewed nonauthored code/tests and
reported no remaining actionable findings after the fixes. JavaScript syntax
and `git diff --check` passed.

The decisive mutation changed the loaded submit handler to rebuild an uncertain
request from the edited controls instead of reusing its pinned body. The network
retry control failed (one send instead of two; one failed, 88.8475ms). In a fresh
unmodified process the same control passed (154.2314ms). Production bytes were
unchanged throughout; the checked `council_decisions.js` SHA-256 was
`ab3e3f2c64153c69b2e778fb012c563af9f1e644478fdadd8a0607ae3e464eaf`.

No full canonical CI, hosted workflow or paid provider was run. OEGOV003 and the
overall OEGOV program remain incomplete.
