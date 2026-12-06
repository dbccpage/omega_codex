# Jeremy's Insanity: Designing a Containerless Universe From Scratch

> **Status:** From-scratch design notebook (`AuthorityEffect: None`).
> Written **before** inspecting existing Lean modules, so we can agree on the core math, Lean types, and open design choices first and then compare against what already lives in the repository.

---

## 1. The Containerless Starting Point: Presence, Pattern-Makers, and `Terms`

Start with **no ambient containers**:

- No pre-installed spatial manifold $\mathbb{R}^d$.
- No pre-installed clock or timeline $t \in \mathbb{R}$.
- No global God's-eye container holding "all objects" or "all relations" from outside.

Instead, there is only what *is*, together with **pattern-makers** (parties) who compare what is placed before them. Any statement has force only **on terms** (`Terms`): what must hold between the participating parties for a comparison, record, or handover to count. There is no outside viewer, and the list of terms may stay open.

### Primitive Comparison Without Containers

To make a first cut without assuming a container, a metric, or even ambient equality as an observable, supply three minimal ingredients:

1. A domain of offered items $X$ (whatever the pattern-makers put on the table—not a container of all reality).
2. A binary comparison map $D : X \to X \to R$, returning a comparison outcome in some value carrier $R$.
3. A zero predicate $Z : R \to \mathrm{Prop}$, declaring which outcomes count as "no difference."

From $(X, D, Z)$ alone, define:

$$
\mathrm{Sameness}_{D,Z}(x,y) \;:=\; Z(D(x,y)),
\qquad
\mathrm{NoSameness}_{D,Z}(x,y) \;:=\; \neg Z(D(x,y)).
$$

Notice what does **not** come for free:

- **Non-identity requires diagonal zero.** Witnessing $\neg Z(D(x,y))$ lets us deduce $x \neq y$ only when we also supply the term $\forall p \in X,\; Z(D(p,p))$ (*self-comparison counts as zero*).
- **Grouping into classes requires equivalence terms.** Reflexivity, symmetry, and transitivity of $\mathrm{Sameness}_{D,Z}$ are separate terms. A finite tolerance (for example, $|a - b| \le 1$ on $\{10, 11, 12\}$) gives pairwise verdicts yet fails transitivity, so no single-label box can encode all pairwise verdicts.
- **Observer agreement is not target satisfaction (the Black-Wall Check).** Two pattern-makers can emit equal reports $r_1 = r_2 = \text{black}$ (so $Z(D(r_1, r_2))$ holds horizontally) while missing two target goals $g_1 = \text{blue}$ and $g_2 = \text{red}$ ($\neg Z(D(\text{black}, \text{blue}))$ and $\neg Z(D(\text{black}, \text{red}))$). Moreover, if $\neg Z(D(\text{blue}, \text{red}))$ holds under diagonal zero, symmetry, and transitivity, no single collapsed report $r$ can satisfy both $Z(D(r, \text{blue}))$ and $Z(D(r, \text{red}))$ simultaneously.

---

## 2. Primitive Difference and Obstruction

Suppose at stage $n$, the universe (as expressed by its pattern-makers) has:

- A finite **glyph inventory** $G_n$ of distinct primitive glyph types, with count $g(n) = |G_n|$.
- A **descriptive system** $\mathrm{MSS}(n)$ built from $G_n$ (its permitted expressions, composition rules, and expressible reports).
- A current **report / presentation map** $\mathrm{Rep}_n : X \to P_n$ landing in the expressions $P_n$ available in $\mathrm{MSS}(n)$.
- An active **protected demand** $\mathrm{Need} : X \to Y$ (a distinction, target, or behavior that the pattern-makers require the system to resolve).

### Definition (Obstruction at Stage $n$)

An **obstruction** $\mathcal{O}$ at stage $n$ is a witnessed collision where $\mathrm{MSS}(n)$'s current report erases a distinction required by $\mathrm{Need}$:

$$
\exists x, y \in X, \qquad \mathrm{Rep}_n(x) = \mathrm{Rep}_n(y) \;\wedge\; \mathrm{Need}(x) \neq \mathrm{Need}(y).
$$

Equivalently, $\mathrm{Need}$ fails to be constant on at least one report fiber $\mathrm{Rep}_n^{-1}(p)$.

No decoder $d : P_n \to Y$ can satisfy $d(\mathrm{Rep}_n(x)) = \mathrm{Need}(x)$ on both $x$ and $y$, because applying $d$ to the equal reports $\mathrm{Rep}_n(x) = \mathrm{Rep}_n(y)$ forces $d(\mathrm{Rep}_n(x)) = d(\mathrm{Rep}_n(y))$, contradicting $\mathrm{Need}(x) \neq \mathrm{Need}(y)$.

(Note: Dynamically, the same pattern extends to two states with equal reports today that diverge after an allowed transition, or to local patch reports that agree on pairwise overlaps yet fail to glue globally around a cycle.)

---

## 3. The Two Rules of Evolution

Once an obstruction $\mathcal{O}$ is encountered at stage $n$, the universe has exactly two lawful responses on the declared `Terms`:

### Rule 1 — Eliminate the Obstruction (Same Stage, $\Delta g = 0$)

Find a lawful repair, redescription, or richer report $\mathrm{Rep}'_n : X \to P_n$ **using only the existing glyph inventory $G_n$ and permitted rules of $\mathrm{MSS}(n)$** such that:

1. Every previously protected distinction from earlier stages is preserved:
   $$
   \forall a, b \in X,\quad \mathrm{Protected}_{<n}(a, b) \implies \mathrm{Rep}'_n(a) \neq \mathrm{Rep}'_n(b).
   $$
2. The active obstruction vanishes (the demand factors through $\mathrm{Rep}'_n$):
   $$
   \forall x, y \in X,\quad \mathrm{Rep}'_n(x) = \mathrm{Rep}'_n(y) \implies \mathrm{Need}(x) = \mathrm{Need}(y).
   $$

When Rule 1 succeeds, the obstruction was **eliminable (gauge / redescription)** within $\mathrm{MSS}(n)$. No lift occurs, and zero fresh glyphs are added ($k = 0$).

### Rule 2 — Build Minimal Structure to Go Around It (Forced Lift $S(n) \to S(n+1)$, $\Delta g = k_{n+1} \ge 1$)

When **every** permitted expression and repair available over $G_n$ leaves $\mathcal{O}$ unresolved, the obstruction is **irreducible at stage $n$**. The system performs a **minimal lift**:

1. **Minimal fresh glyph increment:** Choose the smallest integer $k_{n+1} \ge 1$ such that adjoining $k_{n+1}$ fresh glyph types $\Delta G_{n+1}$ (giving $G_{n+1} = G_n \sqcup \Delta G_{n+1}$) and minimal structure $\Sigma_{n+1}$ resolves $\mathcal{O}$ while preserving all earlier distinctions, and **no** permitted extension with fewer than $k_{n+1}$ fresh glyphs can do so:
   $$
   k_{n+1} \;=\; \min\Bigl\{\, k \ge 1 \;\Big|\; \exists \text{ valid extension } E \text{ over } G_n \sqcup \Delta G,\; |\Delta G| = k,\; E \text{ resolves } \mathcal{O} \text{ and preserves } \mathrm{MSS}(n) \,\Bigr\}.
   $$
2. **Cumulative glyph count along the lift tower ($N \in \mathbb{N}$):**
   $$
   g(N) \;=\; g(0) + \sum_{i=1}^{N} k_i, \qquad k_i \ge 1.
   $$
3. **Typed preservation of the old world (Section / Partial Retraction):**
   Supply an embedding $u_n : P_n \hookrightarrow P_{n+1}$ and a partial reader $\widehat{r}_n : P_{n+1} \to P_n \sqcup \{\mathsf{NON\_DESCENT}\}$ satisfying:
   $$
   \forall e \in P_n,\qquad \widehat{r}_n(u_n(e)) = \mathrm{inl}(e).
   $$
   Every expression from $\mathrm{MSS}(n)$ lifts into $\mathrm{MSS}(n+1)$ and reads back without distortion, while genuinely new stage-$(n+1)$ expressions that do not descend return $\mathsf{NON\_DESCENT}$ instead of silently faking an old reading.

### Exact Counting Example (How Terms Govern Rule 1 vs. Rule 2)

Suppose $G_0 = \{a\}$ ($g(0) = 1$) and the demand $\mathrm{Need}$ has three distinct target values $\{0, 1, 2\}$.

- **Under one-glyph report terms:** A single glyph can emit at most $1$ report; two glyphs emit at most $2$; three glyphs $\{a, b, c\}$ emit $3$. Rule 1 fails at $G_0$, and Rule 2 forces $k_1 = 2$, so $g(1) = 3$.
- **Under finite-word + length-reader terms:** The words $a, aa, aaa$ already separate all three targets using $G_0 = \{a\}$. Rule 1 succeeds with $k = 0$ fresh glyphs.

More generally, on a finite nonempty source $X$ with current report $q : X \to P$ and target $f : X \to Y$, let

$$
K \;=\; \max_{p \in q(X)} \bigl|\, f(q^{-1}(p)) \,\bigr|
$$

be the maximum number of distinct target answers collapsed inside any single report fiber. Resolving all collisions with an auxiliary tag $t(x)$ requires at least $K$ distinct tag values (and at least $\lceil \log_2 K \rceil$ fixed-width binary slots); $K = 1$ corresponds precisely to Rule 1 ($0$ extra tags needed).

---

## 4. $S(n)$ vs. $\mathrm{MSS}(n)$ — What Each One Means

| Object | Role in the Containerless Universe | What It Tracks |
| --- | --- | --- |
| **$S(n)$** | The **witness tower** of forced lifts ($n = 0, 1, 2, \dots$) | Which irreducible obstruction forced lift $n$, the exact minimal glyph increment $k_n \ge 1$ (and tally $g(n)$), and the proof that every cheaper repair ($< k_n$) fails |
| **$\mathrm{MSS}(n)$ (`MSS-N`)** | The **Minimal Symbol System** at stage $n$ | What the universe can express about itself using $G_n$: its syntax, operations, report maps $\mathrm{Rep}_n$, equivalence/quotient classes, and preserved old-stage retractions $\widehat{r}_{n-1}$ |

### Why This Pattern Reappears Across Domains (Including `experiments/riemann_hypo`)

The reason a 30-minute sketch on one sheet of paper keeps showing up in finite state machines, cochain repair, Bell tables, and even `experiments/riemann_hypo` is that **every domain where a coarse projection faces a protected question obeys the same Rule 1 / Rule 2 dichotomy**:

- **Rule 1 (Eliminate / Factor):** Does the current invariant or coarse report already determine the protected question (perhaps aided by domain structure—such as multiplicativity of a Dirichlet character, where checking a single residue generator settles descent across an entire modulus)?
- **Rule 2 (Irreducible Obstruction / Minimal Lift):** When two states collide under the coarse projection and disagree on the protected question, what is the smallest witness, tag, twist, or structural lift that separates them without losing prior invariants?

Claim discipline note: this structural correspondence explains why the *question* ("eliminate within $G_n$ vs. pay a minimal forced lift $k_{n+1}$") travels cleanly into analytic number theory or physics; it does **not** imply that abstract $S(n)$ axioms manufacture analytic theorems or physical laws without each domain's own supplied objects and `Terms`.

---

## 5. Fresh Lean 4 Blueprint (From Scratch — Uncompiled Design Sketch)

Below is a clean, self-contained Lean 4 design written fresh from the blank page (before looking at any existing `.lean` files). Its job is to pin down the exact types we agree on before comparing with the codebase.

```lean
namespace JeremysInsanity

universe u v w

/-! ## 1. Containerless Comparison: D and Z -/

abbrev Difference (X : Type u) (R : Type v) := X → X → R
abbrev ZeroPred (R : Type v) := R → Prop

def Sameness (D : Difference X R) (Z : ZeroPred R) (x y : X) : Prop :=
  Z (D x y)

def NoSameness (D : Difference X R) (Z : ZeroPred R) (x y : X) : Prop :=
  ¬ Sameness D Z x y

/-- Diagonal zero is the exact term needed to infer inequality from a nonzero comparison. -/
theorem ne_of_noSameness {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R}
    (diag : ∀ x, Sameness D Z x x) {x y : X}
    (h : NoSameness D Z x y) : x ≠ y := by
  intro hEq
  subst hEq
  exact h (diag x)

/-- If two target goals are separated under a symmetric, transitive Sameness,
    no single report can match both targets at once (Black-Wall / Blue-Red check). -/
theorem no_single_report_matches_separated_targets {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R}
    (symm : ∀ {a b}, Sameness D Z a b → Sameness D Z b a)
    (trans : ∀ {a b c}, Sameness D Z a b → Sameness D Z b c → Sameness D Z a c)
    {g₁ g₂ : X} (hApart : NoSameness D Z g₁ g₂) :
    ¬ ∃ r : X, Sameness D Z r g₁ ∧ Sameness D Z r g₂ := by
  rintro ⟨r, h₁, h₂⟩
  exact hApart (trans (symm h₁) h₂)

/-! ## 2. Obstruction as Report-Fiber Collision -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep  : X → P
  need : X → Y

/-- An explicit obstruction: equal reports with unequal required answers. -/
structure Obstruction {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) where
  x : X
  y : X
  sameRep : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

/-- Rule 1 target: the protected demand factors through the current report. -/
def Eliminable {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Prop :=
  ∃ decode : P → Y, ∀ x, decode (T.rep x) = T.need x

/-- Any witnessed obstruction rules out a report-only decoder. -/
theorem not_eliminable_of_obstruction {X : Type u} {P : Type v} {Y : Type w}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T := by
  rintro ⟨decode, hDec⟩
  apply obs.diffNeed
  rw [← hDec obs.x, ← hDec obs.y, obs.sameRep]

/-! ## 3. MSS-N Stage, Typed Lift, and the Two Laws -/

/-- What the universe can express at stage n using its current glyph inventory. -/
structure Stage (X : Type u) where
  Glyphs : Type v
  glyphCount : Nat
  Expr : Type v
  rep : X → Expr

/-- A lawful lift from stage n to stage n+1: preserves old readings via a
    partial retraction (none = NON_DESCENT) and preserves all prior separations. -/
structure LawfulLift {X : Type u} (S S' : Stage X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  sectionLaw : ∀ e, retract (embed e) = some e
  preservesPrior : ∀ x y, S.rep x ≠ S.rep y → S'.rep x ≠ S'.rep y

/-- An abstract comparison class of permitted extensions at a given cost budget. -/
structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage X) (need : X → Y) where
  Admissible : (S' : Stage X) → LawfulLift S S' → Prop
  resolves (S' : Stage X) : Prop :=
    ∀ x y, S'.rep x = S'.rep y → need x = need y

/-- Jeremy's Two Laws for responding to an active demand at stage S. -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage X) (need : X → Y) (C : ExtensionClass X Y S need) where
  | eliminate
      (S' : Stage X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : C.resolves S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : C.resolves S')
      (minimal : ∀ (S₀ : Stage X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → C.resolves S₀ → k ≤ l₀.addedGlyphs)

/-- The countable lift tower S(0), S(1), ... with cumulative glyph tally g(N). -/
structure WitnessTower (X : Type u) where
  stage : Nat → Stage X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

end JeremysInsanity
```

---

## 6. Agreement Checklist (Decide Together Before Peeking at Existing Lean Files)

Before we open the existing Lean modules to compare what we already built, let us agree on six sharp design choices:

1. **Stage $S(0)$ Floor (`g(0)`):**
   Should $S(0)$ start at $g(0) = 0$ (zero glyphs, empty inventory before any mark is supplied) or $g(0) = 1$ (one inert mark `<>` that supplies zero carrier distinctions until a pattern-maker adds terms)?
2. **What Earns Cost $+1$ (Glyphs vs. Word Boundaries vs. Rules):**
   In Rule 2, is `addedGlyphs` counting strictly new primitive glyph *types*, or do new structural operations / delimiters / readers (like a word-length reader turning `{a}` into `a, aa, aaa`) carry their own explicit cost in `ExtensionClass`?
3. **Branching vs. Tie-Breaking When Two Minimal Lifts Tie:**
   Suppose two non-isomorphic minimal lifts both resolve $\mathcal{O}$ at cost $k_{n+1}$. Does the universe branch (retaining all non-isomorphic minimal `MSS-(n+1)` realizations), or do we require an explicit secondary cost/symmetry term to pick one?
4. **Local Rule 1 vs. Global Rule 2 (Contextuality & Gluing):**
   When an obstruction is eliminable on every local patch (Rule 1 succeeds on every patch separately) yet irreducible globally (like a non-zero cycle circulation or a CHSH $> 2$ table), should `Obstruction` explicitly carry a **context / patch index** so the lift builds gluing structure rather than adding local glyphs?
5. **What Drives $N \to N + 1$ Toward Countable Infinity?**
   Once a fixed finite carrier $X$ is completely separated, endogenous collisions stop. What generates the next obstruction at stage $N+1$: (a) new pattern-maker demands / fresh items entering $X$, (b) self-description (asking $\mathrm{MSS}(N)$ to encode its own report maps or histories), or (c) changing context / dynamics?
6. **Where Do Pattern-Makers Live?**
   Are the pattern-makers modeled inside $X$, or as indexed observer pairs $(O_i, O_j)$ sharing explicit `Terms` and partial translations $r_{ij} : P_i \rightharpoonup P_j$ without any encompassing container?

---

## 7. Claim Hygiene Summary

1. **What this draft supports:** A clean, container-free mathematical and Lean 4 type specification of Primitive Difference (`D`, `Z`), Obstruction (report-fiber collision), Jeremy's Two Laws (`eliminate` at cost `0` vs. `minimalLift` at forced cost $k \ge 1$), the $S(n)$ glyph tally $g(N)$, and `MSS-N` preservation via typed section/partial-retraction maps.
2. **What it does not support:** Compilation verification (not yet run through Lean), correspondence to existing repository Lean files (intentionally deferred until we align on Section 6), or domain-specific theorems in analytic number theory (`experiments/riemann_hypo`) or physics.
3. **Narrowest defensible claim:** Defining obstruction as report-fiber collision and formalizing Rule 1 (zero-glyph elimination) vs. Rule 2 (minimal forced lift with old-image retraction and explicit lower-bound witness) captures the core mechanics of `S(n)` and `MSS-N` without assuming ambient space, time, or an outside viewer.
4. **Next test needed:** Agree on the six design choices in Section 6, then compare `JeremysInsanity` side-by-side against the existing Lean files (`fm/lean/DifferenceVocabulary.lean`, `PrimitiveDifference.lean`, `SnCarrier.lean`, `Paper001.lean`, and `experiments/riemann_hypo`) to see where they match, where they diverge, and what we want to refine.
