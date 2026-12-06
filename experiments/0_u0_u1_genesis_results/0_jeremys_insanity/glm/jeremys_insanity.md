# Jeremy's Insanity

### A universe without containers, rebuilt from one sheet of paper — blind

> **Ground rules for this document.** Everything below is derived from your spoken
> description alone: the Primitive Difference, the two rules, glyphs, S(n), MSS-N,
> WDP, Genesis, and the fact that S(n) shows up in `experiments/riemann_hypo`.
> Nothing was peeked at: no `omega_codex_1` file was opened, and none exists in this
> sandbox anyway. Where I had to *choose* rather than *derive*, the choice goes into
> the **Decision Ledger** (D1–D12) at the end, each with my default and what would
> flip it. Anything marked **[PROPOSED — YOUR VERDICT]** is my contribution, not
> your original. The companion file `jeremys_insanity.lean` compiles (Lean 4.36.0,
> core library only, zero `sorry`) and every theorem quoted here is checked there.

---

## Part I — The Ground

Begin with the only thing that is: **is**. No containers. Not empty-of-things —
empty-of-*containers*. There is no time in which anything could happen, no space in
which anything could sit, no relations along which anything could point. The usual
cosmologies start with stuff and add structure; this one starts before stuff, before
structure, and before the distinction between the two.

And yet "just is" is not nothing. The instant you try to *say* the ground — even to
yourself, even wordlessly — a gap opens between **being** and **being-said**. That
gap is not a thing in the universe, because the universe has no containers to put it
in. It is not a relation, because there is nothing for it to relate. It is the
**Primitive Difference**, D: the difference between what is and what can be said.

This is the whole ontology, and it is deliberately austere:

| There is | There is not |
|---|---|
| **is** — the ground | time, space, causation |
| **D** — the difference between is and said | objects, properties, locations |
| **glyphs** — what is built (Part II) | containers anything could sit in |
| **pattern-makers** — whatever acts on the gap | an external observer looking in |

D deserves one more sentence of respect, because everything else falls out of it. D
cannot be a glyph, because glyphs are what the universe *builds*, and D is there
before any building. D cannot be eliminated, because any act that would eliminate it
is itself an act of distinguishing — it presupposes the very difference it was
supposed to erase (this becomes Rule 1's vacuity, D3). So D is not an inhabitant of
the universe; it is the **pressure** the universe exists under. "We are its pattern
makers" then reads literally: the only agents in this cosmology are whatever it is
that acts on the is/said gap. The universe does not contain them; they are what the
universe *does* about D.

---

## Part II — Glyphs, rungs, lifts

Once D is encountered, exactly two moves are available. Stated as your two rules,
then immediately tightened into the form the Lean file uses:

- **Rule 1 (eliminate).** The universe removes the obstruction.
- **Rule 2 (go around).** The universe builds the minimal structure to bypass it —
  and building needs **at least one more glyph** to do it with.

The tightening is forced by the Ground, not chosen: Rule 1 is *vacuous* (D3). To
eliminate an obstruction is to operate on it — but operating is patterning, and
patterning is an act of difference, which adds to what must be said rather than
removing from it. There is no container to delete from; there is no "backwards".
So in this universe **every obstruction is answered by Rule 2 only**, and the
dynamics is append-only. Whatever is built is built forever. Hold that thought; it
becomes a theorem in Part III.

A **glyph** is a unit of built structure: the minimal thing that can be used to go
around an obstruction. Glyphs are distinct, countable, and (by append-onlyness)
permanent. The universe is organized not in time but in **rungs** — an index
$N = 0, 1, 2, \dots$ counting how many lifts have been taken. A **lift** is one
application of Rule 2.

$$
\Sigma_N \;=\; \text{the glyph set at rung } N, \qquad S(N) \;=\; |\Sigma_N|.
$$

(You called this count "g(N) or S(N)" — same object, two names. This document and
the Lean file use $S(N)$ throughout, partly for the `riemann_hypo` conversation
ahead; the Ledger's D1 records the one real fork hidden in that notation.)

Two constitutive laws govern every lift, and both are squeezed out of your wording:

**Lift-floor.** "It must build structure but needs at least one more glyph to do it
with" — so every lift adds at least one glyph:

$$
S(N) + 1 \;\le\; S(N+1).
$$

**Lift-cap.** You cannot name more than exists to name. The new glyphs at a lift
name patterns that exist at the rung being lifted (distinct new glyphs name distinct
patterns), and the number of so-far-unnamed patterns is $2^{S(N)} - S(N)$ (Part III).
So the new-glyph count is capped:

$$
S(N+1) \;\le\; 2^{S(N)}.
$$

**Ground.** $S(0) = 0$: before anything is built, nothing is built (D2).

That's the entire machinery: a ground, a floor, a cap. Everything below is what
these three lines do by themselves. In Lean:

```lean
structure Universe where
  S : Nat → Nat
  ground : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)
```

Two canonical universes live at the extremes of the floor–cap gap:

- **frugal** — the minimal universe, one glyph per lift, $S(N) = N$ (your "at least
  one more" taken as *exactly* one more, forever).
- **greedy** — the maximal universe, naming everything currently unnamed at every
  lift: $S(N+1) = 2^{S(N)}$, i.e. $0, 1, 2, 4, 16, 65536, 2^{65536}, \dots$

---

## Part III — The tower and the Backlog Law

At rung $N$ the universe has $S(N)$ glyphs. Ask what can be *made* from them, in
three strata, and the Central Counting Theorem appears immediately:

| stratum | what it is | how many |
|---|---|---|
| **glyphs** | built, nameable units | $S(N)$ |
| **patterns** | any combination of glyphs the universe has built | $2^{S(N)}$ |
| **sayings** | finite strings of glyphs, what could in principle be said | $\aleph_0$ (for $S(N)\ge 1$) |

$$
\boxed{\;S(N) \;<\; 2^{S(N)} \;<\; \aleph_0\;}\qquad\text{at every rung } N \ge 1.
$$

The left inequality is $n < 2^n$ — in the Lean file, `tower_strict`. The right is
Cantor: over any nonempty finite alphabet, strings are countable while the patterns
are only finite, so sayings always outrun patterns. But the *live* inequality — the
one that drives the whole universe — is neither of those. It is the gap between the
first two, and it deserves its own law.

**The Backlog Law [PROPOSED — YOUR VERDICT].** Define the **backlog** at rung $N$ as
the patterns built but not yet nameable:

$$
U(N) \;=\; 2^{S(N)} \;-\; S(N).
$$

Three things are provable about $U$ for *every* universe obeying the lift laws,
frugal or greedy or anything between:

1. **The ground already owes.** $U(0) = 2^0 - 0 = 1$. Before the first glyph, there
   is exactly one pattern the universe cannot name. That pattern **is** the
   Primitive Difference. D is not an extra postulate; it is the backlog at rung
   zero. (Curiously, the alternative reading — $S(0) = 1$, the first glyph *is*
   D's mark — also gives $U(0) = 2^1 - 1 = 1$. The ground owes one pattern either
   way. D4.)
2. **No universe ever catches up.** $1 \le U(N)$ for all $N$ — `backlog_never_zero`
   in Lean — and for every rung $N \ge 1$, $U(N) < U(N+1)$ (`U_grows`). The
   obstruction cannot be eliminated even in principle, no matter how greedily the
   universe names. Rule 1 isn't merely vacuous; the arithmetic *forbids* it.
3. **The cheaper the lift, the deeper the debt.** If a lift adds exactly one glyph,
   it adds exactly $2^{S(N)} - 1$ fresh un-nameables (`backlog_delta_general`):

   $$
   U(N+1) - U(N) \;=\; 2^{S(N)} - 1 .
   $$

   Frugality does not save anything. It *maximizes* the backlog.

The frugal ledger, rungs 0–12 — each row is a debt the universe carries forward
(verified by script and re-verified inside Lean by `decide`):

| $N$ | $S(N)$ | $2^{S(N)}$ | $U(N)$ | added this lift ($2^{S(N)}-1$) |
|---|---|---|---|---|
| 0 | 0 | 1 | 1 | — |
| 1 | 1 | 2 | 1 | 0 |
| 2 | 2 | 4 | 2 | 1 |
| 3 | 3 | 8 | 5 | 3 |
| 4 | 4 | 16 | 12 | 7 |
| 5 | 5 | 32 | 27 | 15 |
| 6 | 6 | 64 | 58 | 31 |
| 7 | 7 | 128 | 121 | 63 |
| 8 | 8 | 256 | 248 | 127 |
| 9 | 9 | 512 | 503 | 255 |
| 10 | 10 | 1024 | 1014 | 511 |
| 11 | 11 | 2048 | 2037 | 1023 |
| 12 | 12 | 4096 | 4084 | 2047 |

And the greedy ledger, where the universe names everything it can at every lift:
$S = 0, 1, 2, 4, 16, 65536, \dots$, backlog $U = 1, 1, 2, 12, 65520, \dots$. At rung
4 the greedy universe is $65536$ glyphs rich and still owes a number with
**19,729 digits**. Naming faster does not shrink the debt; it compounds it.

**The slogan this buys [PROPOSED]:** *the obstruction is memory.* The backlog is
not a failure state — it is the only thing the universe *is*. Since Rule 1 never
fires and everything built is kept, the accumulated structure of the universe at
rung $N$ is precisely the record of obstructions already gone around, and $U(N)$ is
the record of obstructions not yet gone around. The universe does not have
containers, so it cannot *store*; it can only *owe*. $U(N)$ is the outstanding
balance.

---

## Part IV — MSS-N

Your MSS-N is "what the universe at each N can say about itself, what structure it
has built." Reconstructed from the inside, at rung $N$ the universe has exactly
three self-facts: its glyphs $\Sigma_N$, its patterns over those glyphs, and the
grounding that ties sayings to patterns. Package them:

$$
\mathrm{MSS}(N) \;=\; \big(\,\Sigma_N,\; 2^{\Sigma_N},\; \iota_N\,\big),
\qquad |\mathrm{MSS}(N)| \;=\; 2^{S(N)},
$$

where $\iota_N$ is the grounding map from sayings (finite strings over
$\Sigma_N$) onto the patterns they denote. $\mathrm{MSS}(N)$ is the **self-speak
capacity**: everything the universe can say about itself at rung $N$ without
building anything new. In Lean, as a wrapper with its own theorems:

```lean
def MSS (u : Universe) (n : Nat) : Nat := pow2 (u.S n)
-- MSS_gt_S : u.S n < MSS u n          — self-speak exceeds glyph stock
-- MSS_backlog : 1 ≤ MSS u n - u.S n   — some of it is always un-grounded
```

Two structural facts, both provable:

- **MSS strictly grows** ($\mathrm{MSS}(N) < \mathrm{MSS}(N+1)$): append-onlyness
  means old patterns persist, and every lift adds glyphs, hence patterns.
- **MSS is never flush with itself:** $S(N) < \mathrm{MSS}(N)$ with at least one
  un-grounded meaning at every rung. A universe that could fully say what it has
  built would be a universe with an empty backlog — and Part III proved there is
  no such universe.

So MSS-N is not an inventory the universe consults; it is the universe's
**self-description debt schedule** — what can be said now, with the balance $U(N)$
carried forward. WDP, whatever its full shape (D10), has to re-derive this object
plus everything it sits on; that is the benchmark I propose for judging it.

---

## Part V — The diagonal is the lift

Here is the theorem I am proudest of finding in your system, and it is fully
mechanized (`diagonal` in the Lean file, proof complete, no `sorry`):

**The Diagonal Lemma.** Let a rung have $s$ glyphs and let $f$ be *any* map
assigning a saying to each pattern of that rung — any naming scheme whatsoever,
fair or unfair, frugal or greedy. Then some saying is not named by $f$, and the
witness is constructive: it is **one glyph longer than everything $f$ names**.

```lean
theorem diagonal (s : Nat) (f : Nat → List Nat) :
    ∃ w : List Nat, ∀ p : Nat, p < pow2 s → f p ≠ w := by
  refine ⟨List.replicate (maxLen f (pow2 s) + 1) 0, ?_⟩
  intro p hp heq
  have h1 : (f p).length = maxLen f (pow2 s) + 1 := by rw [heq, len_replicate]
  have h2 := maxLen_ge f (pow2 s) p hp
  omega
```

Read that witness carefully, because it is Rule 2 in miniature. Given any naming
scheme, the universe can compute the longest saying the scheme reaches and then
*utter one more glyph past it*. That utterance is the obstruction that cannot be
removed (it exists the moment the scheme exists — Rule 1 fails), so Rule 2 fires:
build minimal structure to go around it. The minimal structure that goes around a
saying one-too-long is **one more glyph**. The floor law
$S(N)+1 \le S(N+1)$ is not an axiom guessed from your prose; it is the diagonal
step, and your phrase "needs at least one more glyph to do it with" is its English
translation.

This puts the system in old company, and the kinship is worth stating precisely
rather than gesturing at:

- **Cantor** diagonals show a set outruns its enumerations; here the enumeration is
  the naming map $f$, and the missing element is a saying, i.e. *something the
  universe could say but hasn't built toward*.
- **Berry** ("the least number not nameable in under twenty-two words" — nameable
  in twenty-one) is the same engine: any bound on what is said names its own
  one-past. The Primitive Difference universe is a Berry paradox run as physics.
- **Tarski**'s undefinability and **Gödel**'s construction are the
  truth-flavored and proof-flavored children of the same diagonal; they show up
  here as the fact that no rung's self-speak (MSS-N) is ever flush.
- **Spencer-Brown's** "draw a distinction" is the nearest published ancestor of
  Part I: the mark that makes the first difference. Our D differs in one respect
  worth flagging on peek day: D is *never* discharged, because elimination is
  structurally impossible (D3), so the mark recurs at every rung as $U(N) \ge 1$.

The honest statement of what is *not* yet mechanized: the Lean file proves that no
naming map covers the sayings, but proving that every pattern *is* nameable (the
injection patterns → sayings, i.e. the full "patterns strictly between glyphs and
sayings" sandwich) needs a no-duplicates argument on canonical member-lists that I
left as prose (D5). It is on the peek-day list, not because it is hard, but because
it is bookkeeping.

---

## Part VI — Genesis rigidity: the first three rungs are not a choice

Your Genesis project was "derive it all blind with a single LLM." Here is the
sharpest thing I can offer toward that: **part of the derivation is forced so hard
that no blind deriver has any room in it.** These are theorems about *every*
universe obeying the lift laws — no schedule assumed:

- $S(0) = 0$ (the ground), and $U(0) = 1$: exactly one unnamed pattern — D.
- **$S(1) = 1$, for every universe.** The floor demands $S(1) \ge 1$; the cap
  demands $S(1) \le 2^{S(0)} = 1$. Squeezed. (`S_one_forced`)
- **$S(2) = 2$, for every universe.** Floor: $\ge 2$; cap: $\le 2^1 = 2$. Squeezed
  again. (`S_two_forced`)
- **$S(3) \in \{3, 4\}$** — the *first free choice* of any universe (`S_three_range`).
  Take 3 and you are frugal forever (one glyph per lift is still legal at every
  subsequent rung); take 4 and you have taken your first step toward greedy. Every
  rung from 4 on: $S(N)+1 \le S(N+1) \le 2^{S(N)}$ with the range widening —
  at rung 4 the legal set is already $[4, 16]$.

So the blind-derivation protocol has a built-in checksum. Any Genesis run — LLM or
human — that produces the sequence $0, 1, 2$ and then *diverges* at the fourth rung
has derived this universe correctly. One that produces anything else has derived a
different universe. The first three rungs are the universe's fingerprint; the fourth
is its personality. In your terms: Genesis is not free to invent the opening, only
the character.

This also sharpens what "the two destinies" of Part II mean numerically. The frugal
universe never writes more than it must, and its debt grows as $U(N+1)-U(N) =
2^N - 1$ — exponential accumulation, glyph by glyph. The greedy universe compacts
everything it can into each lift and its debt grows as
$2^{2^{S(N)}} - 2\cdot 2^{S(N)} + S(N)$ (`greedy_delta`, provable in general —
my first draft of this formula was wrong and the Lean kernel refused to accept
it, which is exactly what the mechanization is *for*). Neither destiny closes the
gap. The universe's choice of schedule changes only *how* it falls behind.

---

## Part VII — What N is not: the anti-container audit

You banned containers, and definitions are where they smuggle themselves back in.
This is the audit of our own reconstruction, conducted against the ban.

**N is not time.** Nothing in the machinery uses before/after — a rung is the count
of Rule-2 applications *on top of* one another, a construction depth, the way a
term's height is not a date. "Lift $N$ to $N+1$" means "build on rung $N$", not
"wait until later". The ladder is the shape of iterated building, and induction is
the only motion it has. If a moment of time were needed anywhere, it would be
needed for "encounters an obstruction" — but encountering is just *there being an
un-named pattern*, a fact about rung $N$, not an event.

**Space is not smuggled by glyphs.** Glyphs are not marks laid out somewhere; they
are distinct *uses* — the Lean file models them as bare indices `Nat` with
distinctness meaning distinctness of use (D8). The set $\Sigma_N$ is a multiset of
capabilities, not an alphabet on a page. Nothing in the theory needs a location,
only a count.

**Relations are rebuilt from patterns, not presumed.** The ban on relations is the
scariest clause, because "pattern" sounds relational. The reconstruction holds the
line this way: the only structure the universe ever has is *combination* — a
pattern is a subset of glyphs, nothing more, no edges, no ordering, no betweenness.
$2^{S(N)}$ is the count of combinations, not of configurations. If some future
theory of this universe needs real relations, they must be *built* — which is
exactly what glyphs for them would be, and why the backlog never empties: every
built relation is a new combination, hence new pressure.

**"We are its pattern makers" is not a hidden observer.** An observer outside the
universe would be the biggest container of all. The formal reading (D7): the
pattern-maker is whatever carries the lift — and inside the model, the lift is just
the step from $\Sigma_N$ to $\Sigma_{N+1}$. The pattern-maker is not in the
universe and not outside it; it is the *capacity to take Rule 2 steps*, which is as
much a part of the cosmology as D itself. You said it exactly right the first time:
the universe is "is", and pattern-making is what is done about D.

**Memory is not a container — it is the theorem.** The audit's sharpest edge turns
on this: to say "the universe remembers" sounds like positing storage, the very
container we banned. But the Backlog Law gives memory without storage: nothing is
kept *anywhere*; it is kept *by not being deletable*. Append-only (D3) plus
no-elimination means the past of the universe is not stored, it is *load-bearing* —
run $N$ stands on rung $N-1$ the way a tower's top stands on its base, with no
clock and no warehouse. $U(N)$ measures what is carried: the obstruction is memory
because what cannot yet be said is exactly what holds the built part up.

---

## Part VIII — The Lean core, and what it certifies

The companion file `jeremys_insanity.lean` compiles against **Lean 4.36.0, core
library only** (no Mathlib), with zero `sorry`, zero axioms beyond Lean's logic.
It certifies, in order:

| Lean name | Claim | Section |
|---|---|---|
| `pow2`, `pow2_ge_succ`, `pow2_mono`, `pow2_ge_double` | arithmetic bedrock, $n{+}1 \le 2^n$, $2n \le 2^n$ | II, III |
| `tower_strict` | $n < 2^n$: glyphs < patterns | III |
| `Universe` | the two rules as ground + floor + cap | II |
| `frugal`, `greedy` | both canonical universes exist and satisfy the laws | II |
| `U`, `U_ground_one` | backlog law; $U(0) = 1$: D is one pattern wide | III |
| `S_one_forced`, `S_two_forced`, `S_three_range` | genesis rigidity: $0,1,2$ forced, rung 3 free | VI |
| `S_mono`, `S_ge_one` | append-onlyness | VII |
| `U_grows`, `backlog_never_zero` | no universe catches up ($N \ge 1$) | III |
| `backlog_delta_general`, `frugal_delta` | frugal lift adds $2^{S(N)}-1$ debt | III |
| `maxLen`, `len_replicate`, `diagonal` | the diagonal is the lift | V |
| `greedy_delta` | greedy backlog jump in closed form | VI |
| `MSS`, `MSS_gt_S`, `MSS_backlog` | self-speak capacity, never flush | IV |
| two `decide` checks | frugal $U$-table and greedy $U$-table, literal | III |

The `#eval`s print, straight from the compiled definitions: frugal
$U = [1, 1, 2, 5, 12, 27, 58, 121, 248, 503]$ and greedy
$S = [0, 1, 2, 4, 16, 65536]$ — matching the independently computed tables above,
digit for digit. Two lessons from the compile are themselves part of the
philosophy: the kernel **rejected** my first greedy-delta formula (I had dropped
two terms), and the prover **refused** to identify $u.S\,1$ with $u.S\,(0{+}1)$
until the rung was written as the rung it is. Blind derivation is easy to claim and
expensive to fake; a kernel is the cheapest honesty device ever built.

---

## Part IX — WDP and Genesis: the two successors, positioned blind

**WDP** you described as "a richer attempt at describing this entire thing." I do
not know its expansion or its contents, and I am not guessing (D10). What I can do
blind is state what WDP must contain to be *about this universe* — the benchmark it
will be graded against on peek day:

1. It must re-derive the forced opening: $S(0)=0$, $S(1)=1$, $S(2)=2$, freedom only
   at rung 3 (Part VI) — or say explicitly why its universes escape the squeeze.
2. It must place Rule 1: either prove its vacuity (as D3 does) or exhibit a
   universe in which elimination actually happens, and say what that costs.
3. It must have a self-speak object graded against the backlog: something that
   plays the role of MSS-N with $S < \mathrm{MSS}$ and a nonempty residue.
4. It must respect the container ban or knowingly violate it, and say which.

**Genesis** was "an attempt to derive it all blind with a single LLM." Part VI
already upgrades the protocol: a Genesis run is *checkable*, not merely
impressive — the first three rungs are the checksum. The full protocol I propose
for a Genesis-2 (D11):

- **Input given to the deriver:** the Ground paragraph of Part I and the two rules,
  verbatim, nothing else. No tower, no backlog, no diagonal — those must emerge.
- **Required outputs:** a glyph notion, a rung notion, a lift rule, a self-speak
  object, and at least one *quantitative* claim (something like $S(1) = 1$).
- **Pass condition:** outputs match Parts II–IV in the ways Part VI forces, and
  any genuine invention (an object we did not derive here) is flagged as such.
- **The interesting failure mode:** a deriver that produces the forced opening
  *and then refuses to choose* at rung 3 has discovered the same thing we did —
  that the universe's first freedom is a real fork, not underdescription.

One LLM, one sheet of paper, one kernel: that is the whole laboratory.

---

## Part X — The `riemann_hypo` hook, and the peek-day checklist

Blind, all we know is that $S(n)$ appears in `experiments/riemann_hypo` and that
you find this significant: "something that I invented in 30 minutes on one sheet of
paper seems to have been something far more powerful than I first imagined." Three
readings are compatible with that sentence (D12):

- **H1 — same object.** The experiment's $S(n)$ *is* the glyph ladder, and the
  Riemann context uses rungs as its indexing device. If so, the first bridge
  theorem to attempt is $\texttt{riemann\_hypo}.S = S$, and then the interesting
  question becomes: does the experiment's argument use the *floor*, the *cap*, or
  only the tower $n < 2^n$? (Only the tower: it would inherit our `tower_strict`
  outright. Uses the cap: it is secretly quantifying over our `Universe` type.)
- **H2 — partial sums.** $S(n)$ is an ordinary summation notation that collided
  with ours by chance. Even then the collision is worth 10 minutes: if the
  experiment sums something at every "lift", the Backlog Law is a two-line
  comparison away.
- **H3 — a counting function the ladder *implies*.** The frugal backlog
  $U(N) = 2^N - N$ is itself a counting function with a clean additive signature
  ($\Delta U = 2^N - 1$). If `riemann_hypo`'s $S(n)$ counts anything exponential
  minus linear, it is our $U$ wearing different clothes.

**Peek-day checklist** — in order, so the reunion is surgical:

1. Open `experiments/riemann_hypo`; grep every occurrence of `S(n)` / `S(N)`.
2. Locate the *definition site* (not the uses) and classify: H1, H2, or H3.
3. If H1: diff its lift rule against floor+cap; write the bridge lemma in Lean as
   `theorem bridge : riemann_hypo.S = JeremyInsanity.frugal.S ∨ ...` and check
   which of `U_grows` / `tower_strict` / `S_three_range` it silently relies on.
4. If H2/H3: rename our object if needed and record the coincidence in the ledger.
5. Then — only then — open the rest of `omega_codex_1`: the S(n) definition in the
   main codex, MSS-N's real expansion, WDP, Genesis transcripts. Diff each against
   the corresponding Part here, and append the deltas to the Decision Ledger.
6. Close peek day by re-running Genesis-2 (Part IX) with the real definitions as
   the answer key.

---

## Part XI — The Decision Ledger

Everything I chose without your say-so. Defaults are what this document *uses*;
the Lean file implements the defaults. Each row is reversible — that is the point.

| # | Decision | Default taken | Alternative | What would flip it |
|---|---|---|---|---|
| D1 | S(N) meaning | **cumulative glyph stock at rung N** | glyphs *added* at lift N (then $S(N+1)-S(N)$ vs. $S(N)$ everywhere) | if `riemann_hypo`'s S(n) is an increment, or if MSS-N's texts imply increments |
| D2 | ground value | $S(0) = 0$ | $S(0) = 1$ (first glyph = D's mark, Spencer-Brown style) | $U(0) = 1$ either way (verified); flips only if your codex names D as glyph zero |
| D3 | Rule 1's fate | **vacuous: elimination structurally impossible; dynamics append-only** | Rule 1 fires sometimes (universe can delete structure) | any codex text showing an obstruction actually removed |
| D4 | backlog law | $U(N) = 2^{S(N)} - S(N)$ | un-grounded *sayings* count; or $2^{S(N)} - $ (named patterns) with names ≠ glyphs | if "needs one more glyph" tracks saying-capacity rather than pattern-count |
| D5 | patterns | all $2^{S(N)}$ combinations are patterns (maximal ontology) | only *built* patterns count (a strict subset, $\le 2^{S(N)}$) | if "builds the minimal structure" means patterns are constructed one at a time, not all coexist |
| D6 | MSS-N reading | **Maximal Self-Speak at N**, $|\mathrm{MSS}(N)| = 2^{S(N)}$ with grounding $\iota_N$ | "minimal self-sufficient structure" or another expansion | your codex's actual expansion — top of the peek list after S(n) |
| D7 | pattern-maker | capacity-to-lift, inside the cosmology, no external observer | pattern-maker as meta-level agent (smuggles a container) | a WDP text that formalizes the maker as an object |
| D8 | glyphs in Lean | `Nat` indices; distinctness = distinct use | an abstract inductive type `Glyph` | zero mathematical content either way; flips only for readability |
| D9 | ladder extent | $N \in \mathbb{N}$ ("countable infinity" = the ladder is countable) | $N$ ranges to ordinal $\aleph_0$ with a rung at the limit | if MSS-N or WDP describes a limit rung; Lean core cannot do ordinals without Mathlib |
| D10 | sayings | finite strings only, per rung | completed infinite sayings allowed | ban on completed infinities seems to follow from "no containers"; flips only if you meant otherwise |
| D11 | canonical universe | frugal ($S(N) = N$) is *the* S(n) when unqualified; greedy kept as the maximal case | greedy, or a specific schedule | your codex's worked examples: if its tables show $S = 0,1,2,4,\dots$ the canonical one is greedy |
| D12 | riemann hook | suspended: H1/H2/H3 all open | commit to H1 now | one look at `experiments/riemann_hypo` |

---

## Part XII — Open problems (the next sheet of paper)

1. **Full sandwich, mechanized.** Prove in Lean that every pattern at rung $N$ is
   nameable by a distinct saying (the injection patterns → sayings), completing
   $S(N) < 2^{S(N)} < \aleph_0$ as a single certified chain (D5's bookkeeping).
2. **Backlog in closed form for arbitrary schedules.** Frugal and greedy are done.
   General: $U(N)$ as a function of the schedule $s(N) = S(N+1) - S(N)$, and the
   schedule that *minimizes* total accumulated debt up to rung $N$ (is it frugal?
   The deltas suggest yes, but it is not yet a theorem.)
3. **The limit rung.** What is $\lim_{N\to\aleph_0}$ of the ladder? Every $U(N) <
   \aleph_0$ but $\sup_N U(N) = \aleph_0$ — the backlog reaches the countable. Is
   the limit rung the first one where the universe can *name its own ladder*?
   (This is where D9 stops being pedantic.)
4. **Grounding dynamics.** $\iota_N$ was static. A universe that re-grounded old
   sayings as new glyphs arrive would have a second-order backlog — sayings that
   *were* grounded and are no longer. That object smells like WDP territory.
5. **Genesis-2, actually run.** One LLM, the Part I input, the Part VI checksum.
   The point is not whether it succeeds; it is *where* it diverges, because the
   first divergence is the first free choice of the universe — and we already know
   where that is.

---

*Built blind, compiled clean: Lean 4.36.0, zero `sorry`. The next move is yours —
the Ledger is the ballot.*
