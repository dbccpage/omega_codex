# OEGOV003: frozen council jurisdiction

AuthorityEffect: None.

Base: `287b5df72e7615caa550e3628cf43665560bdcfe` (merged PR #773).

Configured meetings can now retain a host-owned council graph and declared
motion scope. `CouncilProfile.jurisdiction` is an optional immutable
`CouncilJurisdiction`; the existing profile catalog and configured-start route
carry it into the frozen `DecisionContext`. Clients select a pinned host profile
and cannot provide a graph or scope override in the start command. The context
digest consequently binds this value into existing signed ballots, statements,
receipts and other context-bound commands. Later host configuration changes do
not rewrite an existing meeting.

## Declared graph and scope

The `oegov-council-jurisdiction-v1` payload retains the topology revision, one
declared motion scope, council nodes, typed routes and `authority_effect: None`.
Each node declares exact parent IDs, `can_decide` scope IDs and `cannot_decide`
scope IDs. IDs use the existing bounded identifier grammar. Node and scope
sets and route tuples are sorted canonically; duplicates and ambiguous
allow/deny overlap are refused.

The finite snapshot allows at most 128 councils, 1,024 routes, and 128 entries
in each node's parent, allowed-scope and denied-scope collection. Every parent
and route endpoint must exist in the snapshot. The parent hierarchy must be
acyclic, including all ancestors of each supplied council. The selected council
must be present. Bounds are runtime limits, not historical catalog counts.

`ESCALATION` goes to an immediate declared parent; `DELEGATION` goes from a
parent to an immediate child. `PEER_REVIEW` connects distinct councils with
neither an ancestor of the other. `ADVERSARIAL` and `ORTHOGONAL` retain their
typed endpoints without granting any effect. Reciprocal edges are neither
required nor invented. The parent hierarchy check does not claim that all
typed routes are acyclic: opposite delegation/escalation edges and reciprocal
peer routes are valid. This is a bounded graph check, not a general fibration
proof.

A positive ratification requires the declared scope to appear in the selected
council's `can_decide` set and not its `cannot_decide` set. Missing membership
and explicit denial both return `MOTION_SCOPE_REQUIRES_ESCALATION` before
Blackrod audit or persistence. The aggregate decree validator applies the same
predicate, protecting direct ratification, storage, current receipt checking
and retained review snapshots. Discussion, statements, ballots, vote arithmetic,
rejection and no-quorum closure remain available outside declared scope.
`SUPPORTED_PROPOSAL` therefore describes the vote result, not scope admission.

The host assigns the scope ID. This slice does **not** classify the semantic
content of arbitrary motion text or establish that the text belongs to its
declared scope. Routes are retained evidence for a future appeal transition;
this change does not execute escalation, delegation, appeals or human review.

## Persistence and continuation

Absent jurisdiction remains omitted from legacy profile/context payloads.
Their existing v1 profile hashes, decision storage and receipt bytes remain
unchanged. Absence means unspecified jurisdiction, not an inferred graph or a
claim that a historical meeting passed scope checks.

Configured jurisdiction uses `oegov-council-profile-v2` for profile hashing and
`oegov-standard-decision-v2` for decision storage and receipts. Decoding rejects
v1 envelopes containing jurisdiction, v2 envelopes without it, explicit null,
malformed values and noncanonical nested ordering. Context and ballot signing
formats do not need separate versions: their digests already bind the full
context. Fixture input likewise already retains the complete context.
Decision decoding also rejects duplicate JSON object keys recursively rather
than silently selecting one of two conflicting scope declarations.

Resumption, same-council action review and voted follow-up require the same
complete frozen jurisdiction, including topology revision and declared scope.
This includes refusing configured-to-unspecified substitution in either
direction. They may still select a new roster where the existing transition
allows one. Profile reconstruction and retained review/follow-up decoding keep
the jurisdiction, so new profile pins and v2 receipts survive reopening.
Intentional cross-scope or cross-council routing needs a later explicit
transition; these existing continuations do not silently provide one.

The browser renders the complete retained jurisdiction in profile previews and
meeting readback, including the declared-scope limitation. Its existing forms
accept valid extended contexts and reject malformed or substituted jurisdiction.
Scope-denied meetings remain discussable and negatively closable. Browser
validation provides presentation and continuity checks; server admission remains
the enforcing boundary.

## Targeted evidence

An independently authored public regression created a configured out-of-scope
meeting, submitted a real signed AYE ballot and observed a supported arithmetic
outcome. Before the new gate, finalization reached a forbidden Blackrod audit
sentinel (one failure). After the gate, it returns the typed refusal with the
session, event and outbox rows unchanged.

A separate in-memory mutation disabled the owning
`CouncilJurisdiction.require_decision_scope` predicate. The same public control
failed at the audit sentinel (1 failed, 2.49 s); the original implementation
passed in a fresh process (1 passed, 1.90 s). Production source bytes were
unchanged: SHA256
`1dd559fc902dec14ca3698681a653a2242927f018a4279487edc9f213b4d1ba7`.

Independent review identified a stored duplicate-key ambiguity. The public
read regression returned 200 instead of the expected 500 before repair
(1 failed, 2.32 s); the repaired decoder passes it in the new integration file.

Targeted local results:

- New jurisdiction integration file: 56 passed, 7.00 s. Covers literal legacy
  and v2 hashes, public configured creation/reopen/finalization, negative
  closure, signed-context substitution, graph/schema corruption, public
  resumption and retained v2 review decoding. Review compatibility and
  follow-up reconstruction controls exercise their production seams; they do
  not claim a new full scoped action-review lifecycle rehearsal.
- Existing profile creation, resumption, action review, follow-up and decision
  input regressions: 182 passed, 59.23 s. This run preceded the duplicate-key
  decoder repair; the new-file run subsequently covered valid legacy/v2
  decoding and duplicate rejection on the final decoder.
- Browser jurisdiction, action-review form and statement form: 131 passed,
  562.02 ms; existing decision UI: 83 passed, 145.17 ms. The initial actual
  binder regression hid a valid scoped meeting's statement form (1 failed,
  108.04 ms) before compatibility was implemented.
- Scoped Ruff F/I/C901 (maximum complexity 10) and diff checks passed.
  Two Codex agents independently reviewed the Python changes; the migration
  reviewer and root also reviewed the browser changes independently of their
  author. Reported duplicate-key and browser allow/deny-overlap findings were
  fixed with targeted controls.

Only targeted local Python/browser checks and scoped static checks are used.
No canonical CI, hosted workflow, live provider run or native rebuild is part
of this slice. The remaining OEGOV003 procedure, appeals, additional voting
policies and native decision-consumer requirements remain open.
