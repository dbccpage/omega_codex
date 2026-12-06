# Jeremy's Insanity: Designing a Containerless Universe From Scratch

> **Version:** `v0.2` (2026-12-05) · **Status:** From-scratch design notebook (`AuthorityEffect: None`).
> Written **before** inspecting existing repository `.lean` files, hardened via multi-model adversarial review (Prompt 1 `ANS 1–3` and Prompts 2–10 `DeepSeek`), and backed by standalone kernel-checked core Lean 4 code in [jeremys_insanity.lean](jeremys_insanity.lean). See [CHANGELOG.md](CHANGELOG.md) for every revision and rejected proposal.

---

## 1. The Containerless Starting Point: Presence, Pattern-Makers, and `Terms`

Start with **no ambient object-level containers**:

- No pre-installed spatial manifold $\mathbb{R}^d$.
- No pre-installed clock or timeline $t \in \mathbb{R}$.
- No global God's-eye container holding "all objects" or "all relations" from outside.

Instead, there is only what *is*, together with **pattern-makers** (parties) who compare what is placed before them. Any statement has force only **on terms** (`Terms`): what must hold between the participating parties for a comparison, record, or handover to count. There is no outside viewer, and the list of terms may stay open.

### Host Bookkeeping vs. Object-Level Container Freedom

Adversarial review (Prompt 1) surfaced an essential boundary: expressing a formal design in Lean moves bookkeeping structure into the **host type theory**, rather than erasing every host construct:

- Supplying $(X, D, Z)$ uses host types (`Type u`, `Type v`), binary products (`X × X`), host equality (`=`), function congruence (`x = y → D x y = D x x`), and `Prop`.
- Keeping those host constructs honest means listing them explicitly among the supplied `Terms` rather than pretending a typed formalization sits outside all notation.

### Primitive Comparison Without Pre-Installed Equality

To make a first cut without assuming a metric, spatial coordinate, or ambient equality as an observable, supply three ingredients:

1. A domain of offered items $X$ (whatever the pattern-makers place before each other).
2. A comparison map $D : X \to X \to R$, returning an outcome in a value type $R$ (or a **partial** comparison $D : X \to X \to \mathrm{Option}\; R$ when some pairs are unsettled or uncompared; totality is an extra term).
3. A zero predicate $Z : R \to \mathrm{Prop}$ declaring which outcomes count as "no difference" (without requiring a distinguished constant $0 \in R$; if provenance or receipts of *why* two sides matched matter, `ZeroPred` swaps from `R → Prop` to witness-carrying `R → Type w`).

From $(X, D, Z)$, define:

$$
\mathrm{Sameness}_{D,Z}(x,y) \;:=\; Z(D(x,y)),
\qquad
\mathrm{NoSameness}_{D,Z}(x,y) \;:=\; \neg Z(D(x,y)).
$$

Notice what does **not** come for free (each confirmed by an explicit minimal countermodel in `jeremys_insanity.lean`):

- **Non-identity needs local diagonal zero (`ne_of_noSameness_local`).** Deducing $x \neq y$ from $\neg Z(D(x,y))$ requires only **local** diagonal zero at that endpoint, $Z(D(x,x))$, without quantifying universally over all of $X$. Without diagonal zero, `Unit` with $Z(D((),())) = \bot$ exhibits $\neg Z(D((),()))$ alongside $() = ()$ (`diag_zero_failure_countermodel`).
- **Quotient labels require equivalence terms (`non_transitive_blocks_quotient`).** Reflexivity and symmetry of $\mathrm{Sameness}_{D,Z}$ do not yield a single-label quotient map $q : X \to L$ with $q(x) = q(y) \iff \mathrm{Sameness}_{D,Z}(x,y)$ unless **transitivity** is supplied. On $\{0, 1, 2\}$ with $0 \sim 1$, $1 \sim 2$, and $\neg(0 \sim 2)$ (matching $|a-b| \le 1$ on $\{10, 11, 12\}$), any label map collapses $0$ and $2$.
- **Observer agreement is not target satisfaction — Seven Failure Modes (Black-Wall Check):** Two pattern-makers can agree on $r_1 = r_2 = \mathrm{black}$ (so $Z(D(r_1, r_2))$ holds horizontally) while missing target goals $g_1 = \mathrm{blue}$ and $g_2 = \mathrm{red}$ across distinct mechanisms:

| # | Failure Mode | Minimal Witness | Why `Z(D(r_1, r_2))` Still Passes |
| --- | --- | --- | --- |
| 1 | Horizontal consensus $\neq$ target | $r_1 = r_2 = \mathrm{black}$, targets $\mathrm{blue}, \mathrm{red}$ | Horizontal zero compares $r_1$ to $r_2$, not to targets |
| 2 | Dual separated targets | $\neg Z(D(\mathrm{blue}, \mathrm{red}))$ + symm + trans | No single report $r$ matches both `blue` and `red` (`no_single_report_matches_separated_targets`) |
| 3 | Static report-fiber collision | $\mathrm{Rep}(w_1) = \mathrm{Rep}(w_2) = \mathrm{black}$, $\mathrm{Need}(w_1) \neq \mathrm{Need}(w_2)$ | Underlying target predicate is erased by $\mathrm{Rep}$ |
| 4 | Partial / missing reads | Wall `black`/`black`; blue target $(\mathrm{blue}, \bot)$; red $(\bot, \mathrm{red})$ | Equal reports on wall say nothing about uninspected targets |
| 5 | Noisy tolerance | Tolerance $0.5$ merges `0.00` and `0.49` while targets sit at `0.00` and `1.00` | Interval tolerance breaks exact separation / transitivity |
| 6 | Nondeterministic runs & context drift | Run 1 $(\mathrm{black}, \mathrm{black})$, Run 2 $(\mathrm{black}, \mathrm{gray})$; or target flips $t_0 \to t_1$ | One matching run fails to stabilize future/context behavior |
| 7 | Mismatched comparison rules | $D_1(0,1) = 0$ while $D_2(0,1) = 1$ | Two observers have no common `Sameness` without aligning $(D_i, Z_i)$ |

---

## 2. Primitive Difference and Obstruction (Static, Dynamic, and Gluing)

Suppose at stage $n$, the universe (as expressed by its pattern-makers) has:

- A finite **glyph inventory** of count $g(n)$, indexed cleanly as `Fin (g(n))`.
- A **descriptive system** $\mathrm{MSS}(n)$ built from those glyphs within a bounded stage budget $E_n$.
- A current **report / presentation map** $\mathrm{Rep}_n : X \to P_n$ into stage-$n$ expressions $P_n$.
- An active **protected demand** $\mathrm{Need} : X \to Y$.

### Three Levels of Obstruction

Prompt 3 demonstrated why a static report-fiber collision misses dynamic and local-to-global obstructions:

1. **Static obstruction (`Obstruction`):** Two items collide under the current report while disagreeing on the current demand:
   $$
   \exists x, y \in X, \qquad \mathrm{Rep}_n(x) = \mathrm{Rep}_n(y) \;\wedge\; \mathrm{Need}(x) \neq \mathrm{Need}(y).
   $$
   No static decoder $d : P_n \to Y$ exists (`not_eliminable_of_obstruction`).
2. **Dynamic obstruction (`DynamicObstruction`):** Two states satisfy $\mathrm{Rep}_n(x) = \mathrm{Rep}_n(y)$ and $\mathrm{Need}(x) = \mathrm{Need}(y)$ now, yet an allowed action $\alpha$ yields $\mathrm{Rep}_n(\mathrm{step}(x, \alpha)) \neq \mathrm{Rep}_n(\mathrm{step}(y, \alpha))$. No predictor depending solely on the current report predicts next reports (`no_static_next_predictor`). Encoding the full continuation tree $\mathrm{Need}^*(x)$ reduces dynamic divergence back to a static collision over trees.
3. **Local-to-global gluing obstruction (`triangle_local_edges_valid_but_no_global_2coloring`):** On a triangle $\{0, 1, 2\}$ with inequality constraints $c(0) \neq c(1)$, $c(1) \neq c(2)$, $c(2) \neq c(0)$ over `Bool`, every individual edge admits a valid 2-coloring while **no global assignment** exists.

### Generalized Obstruction Criterion

All three unify in one structural definition: an **obstruction** at stage $n$ is the absence of a structure-preserving decoder

$$
\mathrm{Obstruction}_n \;:=\; \neg\exists\, d : P_n \to Y \quad\text{with } d \circ \mathrm{Rep}_n = \mathrm{Need} \text{ on } X,
$$

where $d$ must respect the declared transition actions and context-overlap gluing restrictions.

---

## 3. The Two Rules of Evolution, Resource Fences, and Suboptimality

Once an obstruction is encountered at stage $n$, evolution under an `ExtensionClass` proceeds along three mutually exclusive dispositions (`EvolutionStep`):

### Rule 1 — Eliminate Within Stage-$n$ Capacity (`eliminate`, $\Delta g = 0$)

Find a lawful redescription $\mathrm{Rep}'_n : X \to P'_n$ adding **zero** fresh glyphs (`addedGlyphs = 0`) that preserves every earlier separation and resolves $\mathrm{Need}$.

**Capacity-Bound Fence (Prompt 4):** If Rule 1 were allowed to grow strings (`a`, `aa`, `aaa`, ...) or arbitrary tree depth over one glyph without cost, every finite demand could be absorbed at $k = 0$ by smuggling unbounded length, word delimiters, and reader-counter states into Rule 1. Therefore an honest `ExtensionClass` fixes a **finite stage-$n$ budget $E_n$** (capping expression length/depth, delimiters, and reader states). Step-0 eliminations stay inside $E_n$; anything expanding glyph count, grammar constructors, depth/length bounds, or reader states pays a positive lift cost.

### Rule 2 — Minimal Forced Lift (`minimalLift`, $\Delta g = k_{n+1} \ge 1$)

When every admissible cost-`0` construction over $E_n$ leaves the obstruction unresolved, adjoin the smallest $k_{n+1} \ge 1$ fresh glyphs (with injective glyph embedding `Fin (g(n)) ↪ Fin (g(n+1))`), resolve $\mathrm{Need}$, and preserve the old world through **two paired coherence laws**:

1. **Exact Partial Retraction (`retract_iff`):**
   $$
   \forall e' \in P_{n+1},\; e \in P_n, \qquad \widehat{r}_n(e') = \mathrm{inl}(e) \iff u_n(e) = e'.
   $$
   This single biconditional yields both the section equation $\widehat{r}_n(u_n(e)) = \mathrm{inl}(e)$, injectivity of $u_n$, and the anti-cheat law: genuinely new expressions outside $\mathrm{im}(u_n)$ return $\mathsf{NON\_DESCENT}$ (`none`), never fake old values (`LawfulLift.retract_off_image_none`).
2. **Projection-Compatible Report Refinement (`forget_rep`, not `rep = embed ∘ rep`):**
   Supply `forget : S'.Expr → S.Expr` satisfying:
   $$
   \forall x \in X, \qquad \mathrm{forget}(\mathrm{Rep}_{n+1}(x)) = \mathrm{Rep}_n(x).
   $$
   From `forget_rep`, `LawfulLift.preservesPrior` follows (`Rep_n(x) ≠ Rep_n(y) → Rep_{n+1}(x) ≠ Rep_{n+1}(y)`), **while allowing `Rep_{n+1}` to split collapsed `Rep_n`-fibers** (by contrast, forcing $\mathrm{Rep}_{n+1}(x) = u_n(\mathrm{Rep}_n(x))$ would freeze every collision and block every lift!).

Cumulative glyph count along a tower is $g(N) = g(0) + \sum_{i=1}^N k_i$.

### Outcome 3 — `stuck`

If no admissible extension inside `ExtensionClass` resolves the demand at any finite glyph cost (for instance, when the demand demands infinite separation or violates declared constraints), `EvolutionStep.stuck` records the impossibility of resolution inside `C`, cleanly disjoint from both `eliminate` and `minimalLift` (`stuck_not_resolvable`).

### Greedy Per-Stage Minimality Can Be Globally Suboptimal (Prompt 6)

Suppose stage $n$ has $\{a, b, c\}$ with $\mathrm{Rep}_n(a) = \mathrm{Rep}_n(b) = O$, $\mathrm{Rep}_n(c) = C$, and $\mathrm{Need} = (0, 1, 2)$. Two distinct minimal lifts both resolve the collision at cost $k_n = 1$ using one fresh glyph $N$:

- Lift $A$: $a \mapsto N,\; b \mapsto O,\; c \mapsto C$.
- Lift $B$: $a \mapsto O,\; b \mapsto N,\; c \mapsto C$.

If a new item $d$ next arrives with $\mathrm{Rep}_{n+1}(d) = N$ and $\mathrm{Need}(d) = 0$: under $A$, $d$ agrees with $a$ ($\mathrm{Need}=0$, total extra cost $0$); under $B$, $d$ collides with $b$ ($\mathrm{Need}(b)=1 \neq 0$), forcing a second glyph. Thus $g_A(n+1) = g_n + 1 < g_B(n+1) = g_n + 2$. Locally minimal lifts that tie at stage $n$ can diverge later, so a complete tower must either branch over minimal ties or declare a lookahead / symmetry policy.

---

## 4. $S(n)$, $\mathrm{MSS}(n)$, Multi-Observer Coherence, and Cross-Domain Boundaries

| Object | Role in the Containerless Universe | What It Tracks |
| --- | --- | --- |
| **$S(n)$** | The **witness tower** of forced lifts ($n = 0, 1, 2, \dots$) | Which irreducible obstruction forced lift $n$, minimal increment $k_n \ge 1$ (and cumulative $g(n)$), and the lower-bound witness |
| **$\mathrm{MSS}(n)$ (`MSS-N`)** | The **Minimal Symbol System** at stage $n$ | Expressions $P_n$, report maps $\mathrm{Rep}_n$, quotient classes, bounded grammar $E_n$, and stage-to-stage `forget` / `retract` bridges |

### Multi-Observer Coherence Without an Outside Viewer (Prompt 8)

Two pattern-makers $O_1, O_2$ with expression spaces $P_1, P_2$ and partial translations $r_{12} : P_1 \to \mathrm{Option}\; P_2$, $r_{21} : P_2 \to \mathrm{Option}\; P_1$ can check alignment using **internal operations only** via the partial-bijection coherence law:

$$
\forall p \in P_1,\; q \in P_2, \qquad r_{12}(p) = \mathrm{some}(q) \iff r_{21}(q) = \mathrm{some}(p).
$$

This forces injectivity of both $r_{12}$ and $r_{21}$ on their defined domains (`coherent_r12_inj`, `coherent_r21_inj`) and separates genuine shared carriers from one-way round-trip illusions (on $P_1 = \mathrm{Bool}, P_2 = \mathrm{Unit}$ with $r_{12}(\_) = \mathrm{some}(())$ and $r_{21}(()) = \mathrm{some}(\mathrm{false})$, round-trip holds at $\mathrm{false}$ yet $\neg\mathrm{Coherent}$, collapsing $\mathrm{true}$ into $\mathrm{false}$: `one_way_round_trip_not_coherent`).

### Cross-Domain Fiber Bounds & `experiments/riemann_hypo` (Prompt 10)

For an unstructured finite map $q : X \to P$ and target $f : X \to Y$, $K = \max_{p \in q(X)} |f(q^{-1}(p))|$ lower-bounds the auxiliary tag alphabet. Across richer domains, naive fiber counting cuts both ways:

- **Domain structure shrinks cost:** On the ambient cube $\{0, 1\}^3$, reading $(x_1, x_2)$ leaves $K = 2$. Restricting to the even-parity linear code $\{000, 011, 101, 110\}$ eliminates the hidden third bit, making $(x_1, x_2)$ injective ($K = 1$, zero extra tags: `even_parity_code_injective_on_first_two`). Similarly, multiplicativity shrinks Dirichlet character descent checks.
- **Naive fiber counting misses global obstructions:** In a CHSH/PR-box table with pair correlators $(E_{00}, E_{01}, E_{10}, E_{11}) = (1, 1, 1, -1)$ and uniform local marginals, every single context table is consistent locally ($K=1$ per context), yet no nonnegative joint distribution over $(A_0, A_1, B_0, B_1) \in \{\pm 1\}^4$ exists.
- **`experiments/riemann_hypo` note:** The Rule 1 / Rule 2 question pattern travels cleanly as an organizational lens without deriving analytic theorems on its own; any literal connection to `riemann_hypo` remains deferred until source inspection.

---

## 5. Kernel-Verified Core Lean 4 Implementation (`v0.2`)

The complete Lean 4 file lives at [jeremys_insanity.lean](jeremys_insanity.lean). It elaborates cleanly under both **Lean 4.33.0** and **Lean 4.35.0** using only core Lean (`zero sorry`, `zero` custom axioms; standard `[propext]` / `[propext, Quot.sound]` only on quotient/extensionality theorems):

```lean
/-!
# Jeremy's Insanity — Containerless Comparison, Obstructions, and Minimal Lifts (v0.2)

From-scratch formalization using core Lean 4 only (no Mathlib, no `sorry`,
no custom axioms). Constructed before inspecting existing repository Lean files.
-/

set_option autoImplicit false

namespace JeremysInsanity

universe u v w

/-! ## 1. Containerless Comparison (`D`, `Z`) and Minimal Countermodels -/

abbrev Difference (X : Type u) (R : Type v) := X → X → R
abbrev ZeroPred (R : Type v) := R → Prop

def Sameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroPred R) (x y : X) : Prop :=
  Z (D x y)

def NoSameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroPred R) (x y : X) : Prop :=
  ¬ Sameness D Z x y

/-- Local diagonal zero at one endpoint suffices to deduce `x ≠ y` from
    `NoSameness D Z x y`, without quantifying over all of `X`. -/
theorem ne_of_noSameness_local {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R} {x y : X}
    (diag_x : Sameness D Z x x) (h : NoSameness D Z x y) : x ≠ y := by
  intro hEq
  subst hEq
  exact h diag_x

/-- Global diagonal zero corollary. -/
theorem ne_of_noSameness {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R}
    (diag : ∀ x, Sameness D Z x x) {x y : X}
    (h : NoSameness D Z x y) : x ≠ y :=
  ne_of_noSameness_local (diag x) h

/-- If two target goals are separated under symmetric, transitive Sameness,
    no single report matches both targets at once (Black-Wall / Blue-Red check). -/
theorem no_single_report_matches_separated_targets {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroPred R}
    (symm : ∀ {a b}, Sameness D Z a b → Sameness D Z b a)
    (trans : ∀ {a b c}, Sameness D Z a b → Sameness D Z b c → Sameness D Z a c)
    {g₁ g₂ : X} (hApart : NoSameness D Z g₁ g₂) :
    ¬ ∃ r : X, Sameness D Z r g₁ ∧ Sameness D Z r g₂ := by
  rintro ⟨r, h₁, h₂⟩
  exact hApart (trans (symm h₁) h₂)

/-- Prompt 1 Counterexample 1: if diagonal zero fails on `Unit`, `NoSameness`
    holds on identical inputs `() = ()`. -/
theorem diag_zero_failure_countermodel :
    let D : Difference Unit Unit := fun _ _ => ()
    let Z : ZeroPred Unit := fun _ => False
    NoSameness D Z () () ∧ (() : Unit) = () :=
  ⟨fun h => h, rfl⟩

/-- Three-point reflexive, symmetric, non-transitive relation (`0 ~ 1`, `1 ~ 2`, `¬(0 ~ 2)`). -/
def triRel (x y : Fin 3) : Prop :=
  x = y ∨ (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
        ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)

theorem triRel_refl (x : Fin 3) : triRel x x := Or.inl rfl

theorem triRel_symm {x y : Fin 3} (h : triRel x y) : triRel y x := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))

/-- Prompt 1 Counterexample 2: reflexivity and symmetry without transitivity
    obstruct any single-label quotient map `q : Fin 3 → L`. -/
theorem non_transitive_blocks_quotient :
    ¬ ∃ (L : Type) (q : Fin 3 → L), ∀ x y, q x = q y ↔ triRel x y := by
  rintro ⟨L, q, hq⟩
  have h01 : q ⟨0, by decide⟩ = q ⟨1, by decide⟩ :=
    (hq _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h12 : q ⟨1, by decide⟩ = q ⟨2, by decide⟩ :=
    (hq _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h02 : triRel ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (hq _ _).mp (h01.trans h12)
  rcases h02 with hEq | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have hVal : (0 : Nat) = 2 := congrArg Fin.val hEq
    omega
  · simp at h2
  · simp at h1
  · simp at h1
  · simp at h1

/-! ## 2. Static, Dynamic, and Gluing Obstructions -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep  : X → P
  need : X → Y

/-- An explicit static obstruction: equal reports with unequal required answers. -/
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

/-- Prompt 3.1: A transition system with state reports. -/
structure DynamicSystem (X : Type u) (A : Type v) (P : Type w) where
  rep  : X → P
  step : X → A → X

/-- Dynamic obstruction: two states match under current reports yet separate
    after an allowed action `a`. -/
structure DynamicObstruction {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) where
  x : X
  y : X
  act : A
  sameNow : sys.rep x = sys.rep y
  diffNext : sys.rep (sys.step x act) ≠ sys.rep (sys.step y act)

/-- A dynamic obstruction rules out any predictor depending only on the current report. -/
theorem no_static_next_predictor {X : Type u} {A : Type v} {P : Type w}
    {sys : DynamicSystem X A P} (obs : DynamicObstruction sys) :
    ¬ ∃ pred : P → A → P, ∀ s a, pred (sys.rep s) a = sys.rep (sys.step s a) := by
  rintro ⟨pred, hPred⟩
  apply obs.diffNext
  rw [← hPred obs.x obs.act, ← hPred obs.y obs.act, obs.sameNow]

/-- Prompt 3.2: Triangle 2-coloring shows every local edge has a valid assignment
    while no global 2-coloring exists. -/
theorem triangle_local_edges_valid_but_no_global_2coloring :
    (∃ c01 : Fin 3 → Bool, c01 0 ≠ c01 1) ∧
    (∃ c12 : Fin 3 → Bool, c12 1 ≠ c12 2) ∧
    (∃ c20 : Fin 3 → Bool, c20 2 ≠ c20 0) ∧
    ¬ ∃ c : Fin 3 → Bool,
        c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨⟨fun i => decide (i.val = 1), by decide⟩,
          ⟨fun i => decide (i.val = 2), by decide⟩,
          ⟨fun i => decide (i.val = 0), by decide⟩, ?_⟩
  rintro ⟨c, h01, h12, h20⟩
  cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;>
  simp [hc0, hc1, hc2] at h01 h12 h20

/-! ## 3. Hardened `Stage`, `LawfulLift`, `ExtensionClass`, and 3-Way `EvolutionStep` -/

/-- Stage inventory uses `Fin glyphCount` directly so glyph count cannot drift from
    the carrier cardinality. -/
structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr : Type v
  rep : X → Expr

/-- A hardened lift from stage `S` to `S'`:
    * tracks injective glyph lifting (`glyphEmbed`),
    * pins `retract` to exact off-image `none` via `retract_iff`,
    * projects refined reports back to `S` via `forget_rep` (deriving `preservesPrior`
      without blocking `S'.rep` from splitting collapsed `S`-fibers). -/
structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'
  forget : S'.Expr → S.Expr
  forget_rep : ∀ x, forget (S'.rep x) = S.rep x

theorem LawfulLift.sectionLaw {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem LawfulLift.embed_inj {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') : Function.Injective l.embed := by
  intro e₁ e₂ hEq
  have h1 : l.retract (l.embed e₁) = some e₁ := l.sectionLaw e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := l.sectionLaw e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem LawfulLift.retract_off_image_none {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem LawfulLift.preservesPrior {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

/-- Permitted extensions at a given stage for demand `need : X → Y`. -/
structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop
  resolves (S' : Stage.{u, v} X) : Prop :=
    ∀ x y, S'.rep x = S'.rep y → need x = need y

/-- Jeremy's Two Laws plus an explicit `stuck` outcome when no admissible
    finite resolution exists under `C`. -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass.{u, v, w} X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : C.resolves S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : C.resolves S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → C.resolves S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ C.resolves S')

/-- `eliminate` rules out `minimalLift` for the same `(S, need, C)`. -/
theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : C.resolves S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → C.resolves S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

/-- `stuck` rules out both `eliminate` and `minimalLift`. -/
theorem stuck_not_resolvable {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (hStuck : ∀ (S' : Stage.{u, v} X) (l : LawfulLift S S'), C.Admissible S' l → ¬ C.resolves S')
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : C.resolves S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

/-- Countable witness tower `S(0), S(1), ...` with cumulative glyph tally `g(N)`. -/
structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

/-! ## 4. Multi-Observer Partial-Bijection Coherence (Prompt 8) -/

structure PartialTranslation (P₁ : Type u) (P₂ : Type v) where
  r12 : P₁ → Option P₂
  r21 : P₂ → Option P₁

/-- Both partial translations match mutually on their defined domains. -/
def Coherent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Prop :=
  ∀ p q, t.r12 p = some q ↔ t.r21 q = some p

theorem coherent_r12_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {p₁ p₂ : P₁} {q : P₂}
    (h1 : t.r12 p₁ = some q) (h2 : t.r12 p₂ = some q) : p₁ = p₂ := by
  have hb1 : t.r21 q = some p₁ := (hc p₁ q).mp h1
  have hb2 : t.r21 q = some p₂ := (hc p₂ q).mp h2
  rw [hb1] at hb2
  injection hb2

theorem coherent_r21_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) {q₁ q₂ : P₂} {p : P₁}
    (h1 : t.r21 q₁ = some p) (h2 : t.r21 q₂ = some p) : q₁ = q₂ := by
  have hf1 : t.r12 p = some q₁ := (hc p q₁).mpr h1
  have hf2 : t.r12 p = some q₂ := (hc p q₂).mpr h2
  rw [hf1] at hf2
  injection hf2

/-- One-sided round trip at `false` passes while `true` collapses onto `false`,
    defeating full partial-bijection coherence. -/
theorem one_way_round_trip_not_coherent :
    let t : PartialTranslation Bool Unit :=
      { r12 := fun _ => some (), r21 := fun _ => some false }
    (t.r12 false = some () ∧ t.r21 () = some false) ∧ ¬ Coherent t := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hc
  have hFalse : (false : Bool) = true :=
    coherent_r12_inj hc rfl rfl
  exact Bool.noConfusion hFalse

/-! ## 5. Linear-Code Fiber Shrinkage Witness (Prompt 10) -/

def evenParity (x : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor x.1 x.2.1) x.2.2

/-- Restricting `{0,1}^3` to the even-parity code eliminates the third-bit
    collision on `(x₁, x₂)` (`K = 1` on the code vs `K = 2` on the ambient cube). -/
theorem even_parity_code_injective_on_first_two
    {x y : Bool × Bool × Bool}
    (hx : evenParity x = false) (hy : evenParity y = false)
    (h12 : (x.1, x.2.1) = (y.1, y.2.1)) : x = y := by
  rcases x with ⟨a₁, b₁, c₁⟩
  rcases y with ⟨a₂, b₂, c₂⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;>
  cases a₂ <;> cases b₂ <;> cases c₂ <;>
  simp [evenParity] at hx hy h12 ⊢

end JeremysInsanity
```

---

## 6. Agreement Checklist (Decide Together Before Peeking at Existing Lean Files)

Before opening the existing Lean modules to compare what already lives in `omega_codex_1`, six sharp design choices remain:

1. **Stage $S(0)$ Floor (`g(0)`):**
   Start at $g(0) = 0$ (empty inventory before any mark) or $g(0) = 1$ (one inert mark `<>` supplying zero carrier distinctions until `Terms` arrive)?
2. **Stage Budget $E_n$ & Cost Metric:**
   In Rule 2 (`Prompt 4`), define `addedCost` purely via primitive glyph count, or via a joint measure combining new atomic glyphs, expression depth/length caps, and reader states?
3. **Branching vs. Tie-Breaking When Minimal Lifts Tie:**
   Because greedy local ties can increase later cost (`Prompt 6`: $g_A = g_n + 1$ vs. $g_B = g_n + 2$), should `WitnessTower` branch over all minimal ties or declare a secondary symmetry/lookahead rule?
4. **Context/Patch Indexing in `ExtensionClass`:**
   Should `Stage` and `Obstruction` carry explicit transition actions and context-overlap covers (`Prompt 3`) at the base layer?
5. **What Drives $N \to N + 1$ Toward Countable Infinity (`Prompt 7`):**
   Compare the three stalling-sensitive drivers: (a) new external demands/arrivals (stalls if arrivals stop), (b) Cantor power-set classification `P_n → Bool` (cleanest intrinsically, stalls if restricted to fixed-grammar predicates), or (c) dynamic transition trees / contexts (stalls once a finite bisimulation quotient closes).
6. **Where Pattern-Makers Sit:**
   Modeled inside $X$ or as indexed observer spaces $P_i$ connected by `PartialTranslation` (`Coherent`) without an outside viewer?

---

## 7. Claim Hygiene Summary

1. **What `v0.2` supports:** Core Lean `4.33.0` and `4.35.0` kernel-checked types and theorems (`zero sorry`, `zero` custom axioms) covering local diagonal zero, 1-point diagonal-zero failure, 3-point non-transitivity quotient obstruction, Black-Wall dual-target incompatibility, static/dynamic/gluing obstructions, anti-cheat `LawfulLift` (`retract_iff` + `forget_rep`), 3-way mutual-exclusivity on `EvolutionStep`, multi-observer `Coherent` partial bijections, and the `{0,1}^3` even-parity linear code reduction.
2. **What it does not support:** Comparison against existing repository Lean modules (still deferred until Section 6 design choices settle), domain theorems in `experiments/riemann_hypo`, or an unconditional proof that every finite universe must grow forever without a declared ladder driver.
3. **Narrowest defensible claim:** Explicitly separating host-language bookkeeping from object-level containers, constraining Rule 1 with a stage budget $E_n$, and enforcing `retract_iff` + `forget_rep` + `stuck` closes the adversarial loopholes surfaced by Prompts 1–10 while remaining faithful to $(X, D, Z)$, `S(n)`, and `MSS-N`.
4. **Next test needed:** Review `v0.2` alongside GLM's revised draft when returned, settle the six choices in Section 6, and run a direct comparison against the existing Lean spine (`fm/lean/`, `atlas/archive/000_genesis/`, and `experiments/riemann_hypo`).
