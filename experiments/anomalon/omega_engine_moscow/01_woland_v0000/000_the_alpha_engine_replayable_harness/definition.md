# The Alpha Engine, defined

*Jeremy H. Carroll — 2026-09-13*
*Licence: CC BY 4.0. Free to read, free to use, free to check.*

This is the short document. The full specification is `paper.md`; the
reasoning drivers are `specs/SPEC_reasoning_upgrade.md`. This file exists to
answer one question plainly: **what is the Alpha Engine?**

---

## The one sentence

> **The Alpha Engine is a reasoning harness whose refusals carry the same
> receipts as its conclusions.**

Everything else follows from taking that seriously.

One clarification, because it is the thing most easily misread. The engine does
not reason *by itself*. Nothing does. Reasoning is a relation among parties —
commitments made, warrants offered, challenges raised, records that survive
being checked by someone who was not there — and a machine alone on a disk is no
more reasoning than a person alone in a room. What the engine is built to be is
a **participant**: the component of such an arrangement that the other parties
can actually audit. That is the whole design goal, and everything below is in
service of it.

---

## The problem it is built against

Reasoning systems — human and machine — share a failure mode. Asserting is
cheap and refusing is free-form. A system will tell you a great deal about what
it concluded, and almost nothing checkable about what it declined to conclude,
or why, or at what cost. So "I don't know" arrives as a shrug, "it's
complicated" as an excuse, and confidence as a substitute for evidence. The gap
between them is where both self-deception and ordinary bullshit live.

The Alpha Engine closes that gap by making a refusal an *object*: typed,
scoped, priced, replayable, and as expensive to emit as an assertion.

---

## The architecture: three things that must never be one thing

The engine separates three acts that most systems fuse.

| Act | What it may do | What it may never do |
| --- | --- | --- |
| **Proposal** | suggest anything, from any source, including an untrusted model | change state |
| **Evaluation** | enumerate, price, compare, quotient | authorize |
| **Authorization** | license a state change | hide that it did |

An untrusted proposer — a large language model, a heuristic, a person with a
hunch — occupies the proposal hole and *only* the proposal hole. It cannot
promote its own suggestion. A high evaluation score is not a licence. And the
licence, when spent, is recorded; authorization cannot happen quietly.

This is the whole safety argument, and it is structural rather than
behavioural. It does not ask the proposer to be honest. It removes the channel
through which dishonesty would have to travel.

---

## The two layers

**Layer 1 — the checker.** A fold over a finite history of admission events.
Every certified state equals the replay of that history from the beginning.
Nothing is true because it was asserted; it is true because it replays.

**Layer 2 — the reasoner.** Two drivers that make the checker *productive*
rather than merely defensive:

- **Branch search.** When evaluation leaves several genuinely tied, genuinely
  different options, the engine keeps them all and searches over them. It does
  not break the tie to look decisive.
- **Dimensional lift.** When the current vocabulary cannot express the
  distinction a problem requires, the engine may add a dimension — under a
  certificate that says it did, and what that cost.

Layer 2 can only spend licences Layer 1 issued, and only by recording the spend.

---

## The invariant: Declared Choice, Never Forced

Every state change is exactly one of two things:

1. a **consequence** — an admission whose replay the checker verifies; or
2. a **declared choice** — a branch selection or a lift, emitted as a record
   carrying its own justification.

There is no third category. Nothing is "obvious", "natural", "canonical", or
"the only sensible reading". Where a human would smuggle a choice in as a
necessity, this engine is required to say: *I chose. Here is the choice, here
is what it cost, here is the branch I did not take.*

That is the engine's honesty organ. It is also, I think, the part worth
defending.

---

## What makes a refusal a receipt

A refusal here is not a shrug. It carries:

- **A type.** Refused for which reason — out of declared scope, no licence, tie
  unresolved, evidence absent, grade unmet.
- **A scope.** Exactly what was refused, and what was *not* refused alongside it.
- **A price.** What it would have cost to answer, under the declared measures.
- **A replay.** The same history, run again, produces the same refusal.
- **A named boundary.** What evidence would change the answer.

So "I don't know" becomes checkable. You can verify that the engine genuinely
could not answer, rather than taking its modesty on trust — and you can see
precisely what would be needed to move it.

This is the part I would show a stranger first.

---

## What it refuses to claim, stated up front

Not in a footnote, because a caveat a reader reaches after the claim has already
done its work is not a caveat.

- It is **not** the engine of reality. It is a harness over one finite calculus.
- A receipt is **not** a proof. A hash match certifies that bytes are the bytes
  that were hashed, and nothing else.
- It does **not** invent its own demands. Every challenge it answers came from
  outside it.
- A search heuristic outside the declared grammar is **not** part of the
  ontology, however well it performs.
- Passing every check means the engine was **well formed**, never that its
  conclusions are true.

Those are load-bearing. An engine that would not state them is not this engine.

---

## How you check it, in one command

```bash
cd genesis/06_alpha_engine
python verify.py --lake lake
```

This replays the demonstration, compares it byte-for-byte against the committed
receipt, runs the test suite including the injection cases, type-checks the
package strictly, resolves every evidence name in the claim ledger, and builds
the Lean package with its axiom census.

Every gate has a **named injection**: a defect deliberately introduced to prove
the gate fails on the exact thing it claims to catch, and recovers when the
defect is removed. A green gate that has never been shown to go red is only a
quiet gate.

---

## Why this is worth building

It would be conventional to say here that this engine "does not reason better
than a large model". That comparison is declined. It presupposes one scale
called reasoning ability with both systems on it — and reasoning is not a
faculty a thing has more or less of. It is a relation among parties:
commitments made, warrants offered, challenges raised, records that survive
being checked by someone who was not there. No isolated system is doing it,
machine or person.

So the honest statement is not a ranking. This is not a language model and is no
substitute for one: no fluent text, no broad knowledge of the world, and it will
not do the work people use those for. Different artefact. What it is built for
is narrower:

**It cannot mislead you about what it did.**

And therefore it can be *joined*. An oracle can only be believed or disbelieved;
neither is reasoning. A participant can be audited, challenged, and corrected —
which is the only way anything gets reasoned about at all.

A system that is often right and occasionally, invisibly wrong is harder to
build on than a system that is less capable and always legible. Capability
without legibility compounds into something nobody can audit — which is roughly
the position the field is in.

And there is a plainer reason. Most of the damage people do to each other with
reasoning is not sophisticated. It is asserting more than we know, hiding the
choice inside the conclusion, and calling a preference a necessity. A machine
that is structurally incapable of doing that is a small thing, but it is a
demonstration that reasoning *can* be conducted with its costs visible from the
start — kindly, up front, without anyone having to be trusted.

That demonstration is free. That is the point of publishing it.

---

## Honest status

- The harness, the drivers, the Lean certificates and the injection suite are
  built and verified locally.
- The Rust mirror of the drivers and one notebook remain outstanding
  (`specs/SPEC_reasoning_upgrade.md` §7).
- Papers 2–5 of the series are unfinished, so this paper cites the sealed source
  repository and Paper 1 rather than a completed series.
- The thesis above is a **design contract**, not a completeness theorem. No
  claim is made that every trustworthy agent must be built this way.
