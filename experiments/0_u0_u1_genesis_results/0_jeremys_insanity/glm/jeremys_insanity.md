# Jeremy's Insanity

### A universe without containers, rebuilt from one sheet of paper — blind

> **Ground rules for this document.** Everything below is derived from your spoken
> description alone: the Primitive Difference, the two rules, glyphs, S(n), MSS-N,
> WDP, Genesis, and the fact that S(n) shows up in `experiments/riemann_hypo`.
> Nothing was peeked at: no `omega_codex_1` file was opened, and none exists in this
> sandbox anyway. Where I had to *choose* rather than *derive*, the choice goes into
> the **Decision Ledger** (D1–D16) at the end, each with my default and what would
> flip it. Anything marked **[PROPOSED — YOUR VERDICT]** is my contribution, not
> your original. The companion file `jeremys_insanity.lean` compiles (Lean 4.36.0,
> core library only, zero `sorry`) and every theorem quoted here is checked there.
>
> **Revision 2** incorporates your pre-adoption review. The **Revision log** below
> maps each of your six points to its fix; Ledger entries D13–D16 record what the
> review changed about the defaults.

---

## Revision log — the pre-adoption review

**1 (frugality inverted) — corrected and mechanized.** Revision 1's "frugality
maximizes the backlog" contradicted its own table. The truth runs the other way
and is now a theorem: every schedule's stock obeys $S(N) \ge N$ (`S_ge_id`) and
$2^S - S$ increases in $S$, hence

$$
U_{\text{frugal}}(N) \;=\; 2^N - N \;\le\; U(N)
\qquad\text{for every schedule}\qquad(\texttt{U\_min\_frugal}).
$$

Frugality *minimizes* the backlog: the frugal universe is the best-case debtor,
and even it never reaches zero. The delta law (a one-glyph lift adds
$2^{S(N)}-1$) was never wrong — only the slogan was.

**2a (zero-glyph bug) — fixed.** `diagonal` is typed: sayings are `List (Fin s)`
— genuine sayings over the stock, glyph indices $< s$ — the theorem requires
`hs : 0 < s`, and the witness is
`List.replicate (maxLen (extend f) (pow2 s) + 1) ⟨0, hs⟩`, built from glyph 0,
which exists because $s \ge 1$. The vacuous $s = 0$ case is no longer claimed.

**2b (length-vs-alphabet leap) — retracted.** The diagonal witness uses only
glyphs the stock already has; it is *already sayable* at rung $N$, so it cannot
force a fresh glyph. What the lemma establishes: no naming map covers the
sayings, hence the self-speak is never flush. The floor law $S(N)+1 \le S(N+1)$
is **Rule 2's cost, a modeling axiom** (D14) — kinship with the diagonal, not
derivation. The cost class is now declared explicitly: `rename`/`eliminate` at
cost 0, `lift k` at cost $k \ge 1$; and under a bounded-length report grammar the
failure changes shape rather than vanishing (bounded sayings $s^L$ are eventually
outnumbered by the $2^s$ patterns).

**3 (Rule 1 by fiat) — retired.** Both moves are first-class. Proved, not
assumed: renames are backlog-neutral (the backlog is a function of the stock
alone); eliminations delete structure (`eliminate_loses_patterns`) and may shrink
the counted debt, but never below one (`eliminate_floor`) — the ground debt
survives every elimination; lifts grow the debt (`lift_grows_debt`). "Rule 1 can
fire; it cannot win" is now a theorem (`cost0_cannot_win`), not a definition.

**4 (cap scope) — relabeled.** `Universe` is a **subset-naming schedule model**
(D13): the cap is a modeling axiom, and the forced-opening theorems are
conditional on the family. The `{a}`-three-way counterexample is recorded — a
one-glyph stock facing three distinguishable terms needs two fresh glyphs (stock
$3 > 2^1$). Genesis rigidity is a checksum *for this family*, not for all
conceivable universes.

**5 (direct model) — built.** `Ground` carries D as a containerless comparison
`D : X → X → R` with zero-test `Z : R → Prop` on an explicit carrier `X` — no
outside viewer, and D is no longer equated with the arithmetic fact $U(0)=1$
(D15; the rhyme is recorded, not asserted). `Obstruction` is a witnessed
report-fiber collision $\exists x\, y,\; \mathrm{rep}\,x = \mathrm{rep}\,y \wedge \mathrm{need}\,x \neq \mathrm{need}\,y$
(`obstruction_blocks`). `MSS` is typed: a ladder of stages with injective
embeddings, preservation of prior distinctions, and a partial retraction —
`some e` on the image, `none` = NON_DESCENT off it (`MSS_preserves`,
`MSS_retract_embed`, `MSS_floor`).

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
before any building. And no act that operates on D can abolish it: operating on
difference uses difference — what that costs Rule 1 is now a theorem about the
two-move model, not a definition (D3, revised). So D is not an inhabitant of the
universe; it is the **pressure** the universe exists under. "We are its pattern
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

The two rules are both first-class **moves**, and their costs are declared up
front (D3 revised, D14): `rename` and `eliminate` cost 0 fresh glyphs; `lift k`
costs $k \ge 1$ — the "at least one more glyph" of Rule 2 is a **cost postulate**,
an axiom of the model, not something the arithmetic derives. What the arithmetic
*does* derive about the moves: renames are backlog-neutral (the backlog depends on
the stock alone); eliminations delete structure and can shrink the counted debt,
but never below one — the ground debt survives every elimination
(`eliminate_floor`, `cost0_cannot_win`); lifts grow the debt
(`lift_grows_debt`). Rule 1 can fire; it cannot win. And when only lifts are
allowed, the dynamics is append-only — whatever is built is built forever — which
is the reading Parts III–VII use.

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

That's the entire machinery of the **subset-naming schedule model** (D13): a
ground, a cost-floor, a naming-cap. It is a family of universes, not the cosmos —
the `{a}` counterexample in Part VI shows what lies outside it. In Lean:

```lean
/-- A subset-naming schedule model of a universe (D13/D14):
    lift_min = Rule 2's cost (axiom); lift_cap = subset-naming (axiom). -/
structure Universe where
  S : Nat → Nat
  ground : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)    -- Rule 2's cost: at least one fresh glyph
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n) -- fresh glyphs name subsets of the stock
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

1. **The ground already owes.** $U(0) = 2^0 - 0 = 1$: before the first glyph,
   there is exactly one pattern the universe cannot name. Revision 2 no longer
   *identifies* that pattern with D (D15): in the direct model D is the
   comparison `Ground.D`, not a count, and equating it with an arithmetic
   identity was the review's correct objection. What survives is the rhyme —
   noted, not asserted — and it is robust: either reading of the ground
   ($S(0)=0$ or $S(0)=1$) leaves exactly one un-nameable at rung zero. D4.
2. **No schedule ever catches up.** $1 \le U(N)$ for all $N$ —
   `backlog_never_zero` in Lean — and for every rung $N \ge 1$, $U(N) < U(N+1)$
   (`U_grows`). Under lift-only dynamics the obstruction cannot be removed at
   all; under the two-move model eliminations *can* shrink the counted debt, but
   never past one (`eliminate_floor`) — the arithmetic corners Rule 1 rather
   than forbidding it.
3. **Even the cheapest lift deepens the debt.** If a lift adds exactly one glyph,
   it adds exactly $2^{S(N)} - 1$ fresh un-nameables (`backlog_delta_general`):

   $$
   U(N+1) - U(N) \;=\; 2^{S(N)} - 1 .
   $$

   And the corrected slogan (D16 — revision 1 had this inverted):
   **frugality *minimizes* the backlog.** Every schedule's stock obeys
   $S(N) \ge N$ (`S_ge_id`) and $2^S - S$ increases in $S$, so $U(N) \ge
   2^N - N = U_{\text{frugal}}(N)$ for every schedule (`U_min_frugal`). The
   frugal universe is the best-case debtor; the greedy universe pays vastly more
   for naming faster; and neither reaches zero.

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

**The slogan this buys [PROPOSED, revised]:** *the obstruction is memory.* Under
lift-only schedules the backlog is a pure record: everything built is kept, so
the structure at rung $N$ is precisely the obstructions already gone around, and
$U(N)$ is the obstructions not yet. Once eliminations are allowed (the two-move
model), the debt can be paid down — but only by *deleting structure*
(`eliminate_loses_patterns`), and never below one (`eliminate_floor`). The
memory reading survives in that honest form: what cannot be deleted — the floor
every stock carries — is what every rung stands on. The universe does not have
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
building anything new. In Lean, as a counting wrapper with its own theorems:

```lean
/-- The typed MSS-N lives in §1 of the Lean file; this is its counting
shadow for the schedule model. -/
def MSScap (u : Universe) (n : Nat) : Nat := pow2 (u.S n)
-- MSScap_gt_S : u.S n < MSScap u n          — self-speak exceeds glyph stock
-- MSScap_backlog : 1 ≤ MSScap u n - u.S n   — some of it is always un-grounded
```

**The typed MSS-N (new in revision 2).** The wrapper above is the shadow; the
object itself is now modeled directly on terms, with no outside viewer:

- **`Ground`** — an explicit carrier `X` of terms; the Primitive Difference as a
  containerless comparison `D : X → X → R` into an arbitrary comparison type; and
  a zero-test `Z : R → Prop` with self-comparison zero and symmetric
  indiscernibility. Transitivity is deliberately not required: quotienting terms
  by indiscernibility would reintroduce a container (an equivalence class to hold
  things in).
- **`Stage`** — a glyph count, a report map `rep : X → List (Fin glyphs)` (a
  saying is a finite list of real glyph indices), and `need : X → Q` recording
  what a correct report must distinguish.
- **`Obstruction`, witnessed** — $\exists x\, y,\; \mathrm{rep}\,x = \mathrm{rep}\,y \wedge \mathrm{need}\,x \neq \mathrm{need}\,y$:
  a fiber collision between the grammar and the demands; a witnessed obstruction
  blocks obstruction-freeness (`obstruction_blocks`).
- **`Lift`, typed** — an embedding of the old stock into the new (`embed`,
  injective), **preservation of prior distinctions** (`a.rep x ≠ a.rep y →
  b.rep x ≠ b.rep y`), and a **partial retraction** `retract` with
  `retract (embed e) = some e` on the image; off the image it returns `none`,
  the **NON_DESCENT** marker (`MSS_preserves`, `MSS_retract_embed`).
- **`MSS N`** — the ladder itself: $N+1$ stages with a typed lift between
  consecutive rungs, plus the floor and cap laws. `MSS_floor`: every rung
  carries the backlog floor.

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
theorem diagonal (s : Nat) (hs : 0 < s) (f : Fin (pow2 s) → List (Fin s)) :
    ∃ w : List (Fin s), ∀ p : Fin (pow2 s), f p ≠ w := by
  refine ⟨List.replicate (maxLen (extend f) (pow2 s) + 1) ⟨0, hs⟩, ?_⟩
  intro p heq
  have h0 : extend f p.val = f p := by unfold extend; rw [dif_pos (Fin.isLt p)]
  have h1 : (extend f p.val).length = maxLen (extend f) (pow2 s) + 1 := by
    rw [h0, heq, len_replicate]
  have h2 := maxLen_ge (extend f) (pow2 s) p.val (Fin.isLt p)
  omega
```

Read the witness with the review's caution (D14), because revision 1 overclaimed
here and the overclaim is retracted: the witness uses only glyphs the stock
already has — it is *already sayable* at this rung — so it cannot force a fresh
glyph. What the lemma establishes is that **no rung's self-speak is ever flush**:
for every naming scheme there is an un-named saying, which is exactly the
always-open residue behind `MSScap_backlog`. The step from "there is an un-named
saying" to "build one more glyph" is Rule 2's **cost postulate** — a modeling
axiom (D14), the same postulate the two-move model declares as `lift k` at cost
$k \ge 1$. The diagonal is the floor law's kinship rhyme, not its derivation.
And under a bounded-length report grammar the failure changes shape rather than
disappearing: bounded sayings $s^L$ grow polynomially in the stock while the
$2^s$ patterns grow exponentially, so a bounded grammar is overrun from the
patterns side instead. Either way, the self-speak does not close.

This puts the system in old company, and the kinship is worth stating precisely
rather than gesturing at:

- **Cantor** diagonals show a set outruns its enumerations; here the enumeration is
  the naming map $f$, and the missing element is a saying, i.e. *something the
  universe could say but hasn't built toward*.
- **Berry** ("the least number not nameable in under twenty-two words" — nameable
  in twenty-one) is the same one-past engine: any bound on what is said names its
  own one-past. (Revision 2 keeps the kinship and drops the physics: the diagonal
  witnesses an un-named saying; the fresh glyph is the cost axiom, not the
  diagonal's verdict.)
- **Tarski**'s undefinability and **Gödel**'s construction are the
  truth-flavored and proof-flavored children of the same diagonal; they show up
  here as the fact that no rung's self-speak (MSS-N) is ever flush.
- **Spencer-Brown's** "draw a distinction" is the nearest published ancestor of
  Part I: the mark that makes the first difference. Our D differs in one respect
  worth flagging on peek day: no rung ever discharges the ground debt — cost-0
  moves cannot reach an empty backlog (`eliminate_floor`) — so the mark recurs at
  every rung as $U(N) \ge 1$.

The honest statement of what is *not* yet mechanized: the Lean file proves that no
naming map covers the sayings, but proving that every pattern *is* nameable (the
injection patterns → sayings, i.e. the full "patterns strictly between glyphs and
sayings" sandwich) needs a no-duplicates argument on canonical member-lists that I
left as prose (D5). It is on the peek-day list, not because it is hard, but because
it is bookkeeping.

---

## Part VI — Genesis rigidity *within the subset-naming model*

Your Genesis project was "derive it all blind with a single LLM." Here is the
sharpest thing I can offer toward that: **part of the derivation is forced so hard
that no blind deriver has any room in it.** These are theorems about every
schedule in the **subset-naming family** — conditional on the cap (D13): they are
a checksum for that family, not for all conceivable universes. Within the family,
no schedule is assumed:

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

What the condition excludes — the review's counterexample, recorded as D13/D14: a
stage holding one glyph $\{a\}$ that faces a **three-way separation demand**
(three terms that must be pairwise distinguishable) needs a two-symbol report
alphabet, hence two fresh glyphs: stock $3 > 2^1 = 2$ (`example : pow2 1 < 3` in
the Lean file). Such a universe violates the cap and leaves the family, and the
rigidity theorems say nothing about it. The family is a model of one naming
discipline — fresh glyphs name subsets of the existing stock — not a law of
universes.

So the blind-derivation protocol has a built-in checksum. Any Genesis run — LLM or
human — that produces the sequence $0, 1, 2$ and then *diverges* at the fourth rung
has derived this universe correctly. One that produces anything else has derived a
different universe — or a universe outside the subset-naming family, which is a
different discovery, not a failure. The first three rungs are the family's
fingerprint; the fourth is its personality. In your terms: Genesis is not free to
invent the opening, only the character.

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
universe and not outside it; it is the *capacity to take Rule 2 steps*, which is
as much a part of the cosmology as D itself. You said it exactly right the first time:
the universe is "is", and pattern-making is what is done about D.

**Memory is not a container — it is the theorem.** The audit's sharpest edge turns
on this: to say "the universe remembers" sounds like positing storage, the very
container we banned. But the Backlog Law gives memory without storage: nothing is
kept *anywhere*; it is kept *by not being deletable*. Under lift-only schedules
that is exact (append-only, D3). Under the two-move model it survives as the
floor: eliminations may delete, but what every stock still owes — one un-nameable
— is never deletable, and that irreducible remainder is what every rung stands
on. $U(N)$ measures what is carried: the obstruction is memory because what
cannot yet be said is exactly what holds the built part up.

---

## Part VIII — The Lean core, and what it certifies

The companion file `jeremys_insanity.lean` compiles against **Lean 4.36.0, core
library only** (no Mathlib), with zero `sorry`, zero axioms beyond Lean's logic.
It certifies, in order:

| Lean name | Claim | Section |
|---|---|---|
| `pow2`, `pow2_ge_succ`, `pow2_mono`, `pow2_ge_double`, `pow2_gap` | arithmetic bedrock, $n{+}1 \le 2^n$, $2n \le 2^n$, gap lemma | II, III |
| `tower_strict` | $n < 2^n$: glyphs < patterns | III |
| `Ground` | D as containerless comparison `D : X → X → R` with zero-test `Z` | I, IV |
| `Stage`, `Obstruction`, `obstruction_blocks` | witnessed report-fiber collision blocks obstruction-freeness | IV |
| `Injective`, `Lift`, `NON_DESCENT` | typed lifting: embed + preserve + retract (`some e` / `none`) | IV |
| `MSS`, `MSS_floor`, `MSS_preserves`, `MSS_retract_embed` | typed MSS-N ladder: floor at every rung, distinctions kept, descent on the image | IV |
| `Move`, `cost`, `eliminate_floor`, `eliminate_loses_patterns`, `eliminate_shrinks_backlog` | both rules as moves; elimination deletes structure, never reaches zero | II |
| `U_step_up`, `lift_grows_debt`, `cost0_cannot_win` | lifts grow the debt; cost-0 moves cannot win | II, III |
| `Universe` | subset-naming schedule model: ground + cost-floor + naming-cap (D13/D14) | II |
| `frugal`, `greedy` | both canonical schedules exist and satisfy the laws | II |
| `U`, `U_ground_one` | backlog law; $U(0) = 1$: one un-nameable at the ground (rhyme with D, not identity — D15) | III |
| `S_one_forced`, `S_two_forced`, `S_three_range` | forced opening *within the family*: $0,1,2$ forced, rung 3 free (D13) | VI |
| `S_mono`, `S_ge_one`, `S_ge_id` | append-onlyness; stock ≥ rung | VII |
| `U_grows`, `backlog_never_zero` | no schedule catches up ($N \ge 1$) | III |
| `backlog_delta_general`, `frugal_delta` | one-glyph lift adds $2^{S(N)}-1$ debt | III |
| `U_min_frugal` | frugality pointwise *minimizes* the backlog (D16) | III |
| `maxLen`, `len_replicate`, `extend`, `diagonal` | typed diagonal: an un-named saying always exists (does NOT force a glyph, D14) | V |
| `greedy_delta` | greedy backlog jump in closed form | VI |
| `MSScap`, `MSScap_gt_S`, `MSScap_backlog` | counting shadow of self-speak, never flush | IV |
| `example : pow2 1 < 3` | the `{a}`-three-way counterexample, arithmetically (D13) | VI |
| two `decide` checks | frugal $U$-table and greedy $U$-table, literal | III |

The `#eval`s print, straight from the compiled definitions: frugal
$U = [1, 1, 2, 5, 12, 27, 58, 121, 248, 503]$ and greedy
$S = [0, 1, 2, 4, 16, 65536]$ — matching the independently computed tables above,
digit for digit. Three lessons from the compile are themselves part of the
philosophy: the kernel **rejected** my first greedy-delta formula (I had dropped
two terms), the prover **refused** to identify $u.S\,1$ with $u.S\,(0{+}1)$
until the rung was written as the rung it is, and this revision's review-fixes
survived it too — the corrected frugality theorem, the typed diagonal, and the
two-move model all compile as stated. Blind derivation is easy to claim and
expensive to fake; a kernel is the cheapest honesty device ever built.

---

## Part IX — WDP and Genesis: the two successors, positioned blind

**WDP** you described as "a richer attempt at describing this entire thing." I do
not know its expansion or its contents, and I am not guessing (D10). What I can do
blind is state what WDP must contain to be *about this universe* — the benchmark it
will be graded against on peek day:

1. It must re-derive the forced opening: $S(0)=0$, $S(1)=1$, $S(2)=2$, freedom only
   at rung 3 (Part VI) — or say explicitly why its universes escape the squeeze.
2. It must place Rule 1 against the two-move model: either prove cost-0 moves
   cannot win (as `eliminate_floor` does) or exhibit an obstruction that
   elimination actually discharges — and say what that costs.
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
| D3 | Rule 1's fate | **modeled, not pre-judged: eliminate/rename at cost 0, lift at cost ≥ 1; proved: cost-0 moves never empty the backlog (`eliminate_floor`)** | revision 1's "vacuous by definition" — retired by the review | a codex text in which elimination discharges the ground debt (the arithmetic says it cannot) |
| D4 | backlog law | $U(N) = 2^{S(N)} - S(N)$ | un-grounded *sayings* count; or $2^{S(N)} - $ (named patterns) with names ≠ glyphs | if "needs one more glyph" tracks saying-capacity rather than pattern-count |
| D5 | patterns | all $2^{S(N)}$ combinations are patterns (maximal ontology) | only *built* patterns count (a strict subset, $\le 2^{S(N)}$) | if "builds the minimal structure" means patterns are constructed one at a time, not all coexist |
| D6 | MSS-N reading | **Maximal Self-Speak at N**, $|\mathrm{MSS}(N)| = 2^{S(N)}$ with grounding $\iota_N$ | "minimal self-sufficient structure" or another expansion | your codex's actual expansion — top of the peek list after S(n) |
| D7 | pattern-maker | capacity-to-lift, inside the cosmology, no external observer | pattern-maker as meta-level agent (smuggles a container) | a WDP text that formalizes the maker as an object |
| D8 | glyphs in Lean | `Nat` indices; distinctness = distinct use | an abstract inductive type `Glyph` | zero mathematical content either way; flips only for readability |
| D9 | ladder extent | $N \in \mathbb{N}$ ("countable infinity" = the ladder is countable) | $N$ ranges to ordinal $\aleph_0$ with a rung at the limit | if MSS-N or WDP describes a limit rung; Lean core cannot do ordinals without Mathlib |
| D10 | sayings | finite strings only, per rung | completed infinite sayings allowed | ban on completed infinities seems to follow from "no containers"; flips only if you meant otherwise |
| D11 | canonical universe | frugal ($S(N) = N$) is *the* S(n) when unqualified; greedy kept as the maximal case | greedy, or a specific schedule | your codex's worked examples: if its tables show $S = 0,1,2,4,\dots$ the canonical one is greedy |
| D12 | riemann hook | suspended: H1/H2/H3 all open | commit to H1 now | one look at `experiments/riemann_hypo` |
| D13 | lift_cap | **modeling axiom of the subset-naming family**; the `{a}`-three-way demand violates it (stock $3 > 2^1$) | cap as a law of all universes (revision 1's implicit reading) | a codex definition of lifts whose fresh glyphs name beyond the stock's subsets |
| D14 | floor law | **Rule 2's cost postulate, an axiom**; the diagonal does NOT derive it | derived from the diagonal (revision 1's overclaim, retracted) | an explicit report grammar + cost class under which the "+1" is forced |
| D15 | D vs $U(0)$ | **D is `Ground.D`, a comparison; $U(0)=1$ is a recorded rhyme, not an identity** | D = the ground backlog (revision 1) | your codex, if it explicitly identifies them |
| D16 | frugality | **minimizes the backlog** (`U_min_frugal`) | maximizes (revision 1, inverted) | — settled by theorem; no verdict needed |

---

## Part XII — Open problems (the next sheet of paper)

1. **Full sandwich, mechanized.** Prove in Lean that every pattern at rung $N$ is
   nameable by a distinct saying (the injection patterns → sayings), completing
   $S(N) < 2^{S(N)} < \aleph_0$ as a single certified chain (D5's bookkeeping).
2. **Backlog in closed form for arbitrary schedules.** Frugal and greedy are done,
   and frugality's pointwise minimality is now a theorem (`U_min_frugal`). Still
   open: $U(N)$ in closed form as a function of the schedule
   $s(N) = S(N+1) - S(N)$, and the schedule that *minimizes total accumulated
   debt over a window* of rungs (the pointwise answer suggests frugal, but the
   windowed statement is not yet a theorem).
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

*Built blind, reviewed, re-built: Lean 4.36.0, zero `sorry`, revision 2. The next
move is yours — the Ledger is the ballot.*
