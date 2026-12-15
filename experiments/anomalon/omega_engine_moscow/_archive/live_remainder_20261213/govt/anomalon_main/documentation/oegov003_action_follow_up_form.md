# OEGOV003: prepare and retain voted follow-ups in the browser

AuthorityEffect: None.

Base: `6f7936dbb44cbaf2ca84b6fbaeee5d4de876983a` (merged PR #769).

The existing action-review form now offers FOLLOW_UP and seven child inputs:
fresh session ID, admitted profile ID and digest, topic, motion ID and exact
text, and evidence digest. Motion revision is fixed to 1. The form prepares the
exact canonical v2 review motion before reviewing-session pins exist. The
operator uses the existing configured-meeting and voting procedure to finalize
that motion separately, then supplies its pins here.

The existing action-review endpoint retains that separately finalized review
and creates the child atomically. Its response remains the source meeting. The
browser displays the retained child specification and creation pins without
synthesizing a child link or claiming the child's current status. The child
needs its own voting grants and votes; no execution is requested. Current host
profile admission, review authentication, global child-ID collisions and pair
creation remain server checks.

## Exact form and retry behavior

FOLLOW_UP sends exactly thirteen top-level fields, including its exact eight-
field child specification. CLOSE and DEFER retain their twelve-field bodies
and omit `follow_up`. Child fields are hidden, disabled and not required for
those dispositions, so native form validation cannot block their submission.

The child must differ from the source and reviewing session IDs. A fresh
command cannot reuse a child ID already retained in the source history. Topic
and motion are textareas, preserving multiline input. JavaScript enforces
Unicode code-point limits of 1,024 and 65,536 respectively and rejects invalid
Unicode. The complete ASCII-escaped canonical reviewing motion must fit 65,536
characters on both preview and submission; fitting the child's individual
text limit alone does not make the reviewing motion admissible.

For historical requests, LF-normalized topic, motion and reason must match the
retained text, and all other fields must match exactly. The body then uses the
original retained strings, attempt, predecessor and source revision, preserving
CRLF and CR bytes even after later source captures, reviews or closure. Fresh
capacity and closed-action gates do not prevent that exact retry.

The existing uncertain-request path pins the complete serialized body. Editing
controls after a lost response cannot retarget its child or motion. Each send
requires a fresh credential; credentials never enter browser storage. New
meeting reads invalidate delayed responses through the existing display guard.

A successful acknowledgment must retain the original source and histories and
match every command field, including the full nested child specification. The
retained child context must also have the same council, contract and policy as
the source and the child's specified motion ID, revision and evidence digest.
Browser checks do not authenticate ballot signatures, reconstruct the profile
digest or recompute motion/context hashes; the configured service owns those
checks.

## Targeted verification

The actual binder initially emitted no POST for a valid complete FOLLOW_UP
command. The independent fixture expected the exact thirteen-field body; this
new control failed before implementation (one failed, 85.9756ms).

```text
node --test --test-name-pattern='^FOLLOW_UP' omega_engine_governance/tests/frontend/council_action_review_form.test.cjs
node --test omega_engine_governance/tests/frontend/council_action_review_form.test.cjs
```

The 22 new FOLLOW_UP cases passed (328.9444ms), then all 56 cases in the affected
file passed (515.1801ms). These tests drive the actual binder with independent
canonical motion, receipt and record fixtures. They cover exact field sets,
preview before pins, no extra child request, hidden legacy fields, malformed
inputs, all eight nested acknowledgement substitutions, uncertain transport/
JSON/refusal/foreign-ack retries, busy sends, stale fetch/JSON completion, raw
historical text after later captures and CLOSE at ledger/revision capacity,
known child reuse, literal DOM sinks and absent browser credential storage.
Boundary positives include a 1,024-code-point non-BMP topic and a complete
65,536-character ASCII reviewing motion; the next character refuses dispatch.
These are DOM/transport harness results, not a fresh backend or native run.

Two Codex agents independently reviewed the production changes and tests with
no remaining actionable code findings. Review narrowed the documentation to
the actual browser context checks; profile and motion hash validation remain
server responsibilities. JavaScript syntax and `git diff --check` passed.

A mutation removed only the actual nested-spec acknowledgement comparison from
the loaded browser module. The child-ID substitution then replaced the selected
record and failed the unchanged-display assertion (one failed, 161.2431ms).
The same control passed in a fresh unmodified process (92.254ms). Production
bytes remained unchanged; `council_decisions.js` SHA-256 was
`bae8e87330f86e8f2b6261ca68382e545c135b27fae3877329a728fe6cc47656`.

No full canonical CI, hosted workflow dispatch or paid provider was run.
OEGOV003 and the overall OEGOV program remain open.
