# Two Reports, One Demand

## The obstruction from which trust, shell companies, and lost keys all arise

**Status:** draft, ANA-006-COGOPS series, manuscript 248.
**AuthorityEffect:** None.

## 0. The obstruction

Let `R` be a report function and `A` be a demand function on a finite
carrier `S`. The obstruction is a pair `(x, y)` in `S` with

```
R(x) = R(y)      and      A(x) != A(y).
```

Two reports are equal. The demand of the reports' input is not equal.
That is the whole obstruction. Everything in this paper is a consequence
of it.

A report is what a container can show: a registry entry, a marginal,
a hash, a name as spelled. A demand is what must be done with the
input: who owns this, who may spend this, which keys open this door.
When `R(x) = R(y)` and `A(x) != A(y)`, the container cannot tell `x`
from `y`, but the world can — and the world will act on the difference
the container cannot see.

## 1. God's only two rules

When the obstruction appears, there are exactly two moves. There is no
third.

**Rule 1 — Resolve it.** Change the report so the difference is
visible: refine `R` until `R(x) != R(y)`. Add a desk, a check, a
certificate, a bit. Resolution costs something — a bit, an inspection,
a veto, a referent — and the price is exact and finite on the carrier
at hand. Manuscript 222 prices it: locating a faulty desk costs one
responsive inspection or three scheduled ones. Manuscript 225 prices
the referents. Manuscript 226 prices the memory.

**Rule 2 — Create structure.** Change the world so the difference no
longer matters, or so it is carried somewhere else: a new container, a
new jurisdiction, a new key, a new name, a new trust deed. Structure
creation also costs something — and it creates a new carrier, with its
own reports, its own demands, and its own obstructions waiting at the
next handoff.

That is all. Resolve it, or create structure. Every institution, every
audit, every shell company, every lost key is one of these two moves,
repeated.

## 2. The finite witness

The smallest carrier that shows the obstruction is `S = {00, 01, 10, 11}`,
two bits. Let `R` be the two full coordinate marginals and `A` be the
support:

|  | support | `R` (marginals) | `A` (support) |
|---|---|---|---|
| `x` | `{00, 11}` | `{0,1} × {0,1}` | `{00, 11}` |
| `y` | `{01, 10}` | `{0,1} × {0,1}` | `{01, 10}` |

`R(x) = R(y)` exactly — both marginals are `{0,1}` on both coordinates.
`A(x) != A(y)` exactly — the supports are disjoint. This is manuscript
241, restated as the obstruction: equal reports, unequal demands.

Resolve it (Rule 1): add one bit to the report — the parity of the two
coordinates. `parity(x) = 0`, `parity(y) = 1`. The price is one bit,
and the obstruction is gone on this carrier.

Create structure (Rule 2): split the carrier into two containers, one
holding `{00, 11}` and one holding `{01, 10}`, and route every demand
to the container named by a new label. The price is a new label, a new
routing rule, and a new handoff — and the obstruction now lives at the
router, which must decide which container a demand belongs to.

The witness script `finite_witness.py` checks both moves in exact
integers: the marginals are equal, the supports are disjoint, the
parity bit separates them, and the split containers each answer their
own demands.

## 3. The shell company is the obstruction, weaponized

A shell company is a representation chain built so that the obstruction
holds at every handoff, on purpose.

- **The report** is the registry entry: a company name, a director, a
  registered office. Two chains can present identical reports —
  the same nominee director, the same agent, the same address — while
  the **demand** differs: one chain's beneficial owner is a pension
  fund, the other's is a sanctioned person. `R(x) = R(y)`,
  `A(x) != A(y)`.
- **Rule 1, refused.** The chain is designed so that resolving it is
  expensive: the bit that would separate the two chains lives in a
  jurisdiction that does not publish it. The price of resolution is
  not a bit but a treaty, a leak, or a lawsuit.
- **Rule 2, exploited.** Each border crossing creates structure: a new
  company, a new trust, a new account. Every new container carries the
  same report shape and a different demand, and the obstruction
  reproduces at the new handoff. This is why the network is a *chain*:
  structure creation is the business model.

Find & Foil is Rule 1 applied by someone else. It does not attack the
owner. It computes, from the open record, the one bit that separates
the chains — the Fiedler cut, the `H¹` class, the convergence rate —
and it presents that bit to a container that can act on it: a bank, a
registry, a nominee's insurer. When the bit lands, the obstruction is
resolved from the outside, and the money is orphaned: the owner cannot
reach it without surfacing, and surfacing is exposure. The two rules
are symmetric. The owner used Rule 2 to hide; the auditor uses Rule 1
to reveal. Both pay the price in full.

## 4. The lost key is the obstruction at personal scale

You lose your keys. The report is the same — the door, the lock, the
house — but the demand has changed: yesterday the input (your key)
opened it, today the input (no key) does not. `R` is equal; `A` is not.

- **Rule 1:** resolve it — cut a new key from a record (the locksmith's
  file), or pick the lock (a new report on the same input). The price
  is the record, or the skill.
- **Rule 2:** create structure — change the lock, change the door,
  move house. The price is a new container and a new handoff, and the
  obstruction now lives at the new lock.

A name works the same way. Two people with the same name present equal
reports to a system that demands a unique referent. The system must
either resolve it (add a middle name, a number, a biometric — one more
bit) or create structure (a new namespace, a new registry). Forgetting
a name is the obstruction in reverse: the demand is still there, but
the report you can produce no longer separates the person you mean
from everyone else with that name.

There is no ambient container that holds the key, the name, or the
owner for free. That is the point of the program, and the reason the
obstruction keeps reappearing: every container is finite, every handoff
can lose a bit, and the world acts on the difference the container
cannot see.

## 5. What the program has already shown

The obstruction `R(x) = R(y)`, `A(x) != A(y)` is the running
discriminating pair of the whole program, under different names:

- **241:** disjoint supports with equal full marginals — the witness
  of §2, in its original form.
- **243:** a public report diagnoses a capability exactly when the
  capability is constant on the report's fibres — i.e. exactly when
  there is *no* pair `(x, y)` with `R(x) = R(y)` and `A(x) != A(y)`
  inside the fibre. The obstruction is the precise failure of
  diagnosis.
- **234:** three cases are minimal for a deterministic recoverability
  drop from 2 to 1 to 0 — the price of the obstruction, counted in
  questions the container can no longer answer.
- **222:** path comparisons identify a faulty desk; locating it costs
  one responsive inspection or three scheduled ones — the price of
  Rule 1, counted in inspections.
- **228:** teaching a successor after records are lost costs one, two
  or four replies depending on the prompts — the price of Rule 2,
  counted in replies.
- **221, 226, 232:** what must survive until handoff, what a desk must
  remember after an acknowledgment is lost, what must survive a
  handoff — the price of keeping the obstruction from arising in the
  first place, counted in bits.

The shell-company specs (Find & Foil, GTLA six-layer tower, Ascent
Tower poset/cohomology/RG) are the same obstruction with money
attached and with Rule 2 industrialized. The observer-QM suite is the
same obstruction with reports and readouts attached. The program is
one obstruction, studied wherever it appears.

## 6. The claim, bounded

This paper shows, on the finite carrier `{00, 01, 10, 11}` and in the
shell-company and lost-key instances, that the trust problem arises
from the single obstruction `R(x) = R(y)` with `A(x) != A(y)`, and
that the only moves are to resolve it or to create structure, each at
a finite, stated price.

It does not show that every trust problem in the world is this
obstruction, or that the price of resolution is always payable, or
that structure creation is always available. It shows the shape of the
problem where the program has already priced it — and names the two
rules by which it is always, in the end, answered.
