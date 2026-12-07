/-!
# Combined Core Formalization (GLM + GenesisOriginal + Cosmos + Bridge)

AuthorityEffect: None.
Combines glm/jeremys_insanity.lean, genesis_original/jeremys_insanity.lean,
and cosmos/cosmos.lean under scoped namespaces without modifying the source archives,
and adds constructive cross-folder bridge theorems and counter-witnesses in Combined.Bridge.
-/

set_option autoImplicit false

namespace Combined.GLM
section
/-!
# Jeremy's Insanity — the Primitive Difference universe (core formalization)

Revision 2 — post-review. Every change is traceable to the Decision Ledger in
`jeremys_insanity.md`:

  * The direct model comes first: `Ground` carries the Primitive Difference as a
    containerless comparison `D : X → X → R` with zero-test `Z : R → Prop` on an
    explicit carrier `X` — no outside viewer; D is NOT equated with any
    arithmetic count (D15).
  * `Obstruction` is a witnessed report-fiber collision
    `∃ x y, rep x = rep y ∧ need x ≠ need y`; `MSS` is a typed ladder of stages
    with injective embeddings, partial retractions (`some e` on the image,
    `none` = NON_DESCENT off it), and preservation of prior distinctions (D6).
  * Both rules are modeled as moves: `Move.rename` / `Move.eliminate` at cost 0,
    `Move.lift k` at cost k ≥ 1. What is *proved*, not assumed: cost-0 moves can
    never empty the backlog (`eliminate_floor`), eliminations delete structure
    (`eliminate_loses_patterns`), lifts grow the debt (`lift_grows_debt`).
    Revision 1's "Rule 1 is vacuous" is retired (D3 revised).
  * The old `Universe` is relabeled: a **subset-naming schedule model**. Its cap
    `S(n+1) ≤ 2^S(n)` is a modeling axiom (D13), so the forced-opening theorems
    are conditional on that family, not a general Genesis checksum. The
    `{a}`-three-way counterexample is recorded (D14).
  * `diagonal` is typed over `List (Fin s)` with `hs : 0 < s` — no zero-glyph
    bug — and proves exactly what it proves: some saying is unnamed. It does
    NOT force a fresh glyph; the floor law stays Rule 2's cost axiom (D14).
  * `U_min_frugal`: within the schedule family, frugality pointwise *minimizes*
    the backlog — correcting revision 1's inverted slogan (D16).
-/


/-! ## 0. Powers of two, by hand -/

/-- 2^n, defined recursively so nothing depends on Mathlib. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl
@[simp] theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl
@[simp] theorem pow2_one : pow2 1 = 2 := rfl
@[simp] theorem pow2_two : pow2 2 = 4 := rfl

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih =>
      have h1 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
      omega

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  have := pow2_ge_succ n
  omega

/-- Monotonicity of 2^n. -/
theorem pow2_mono (a : Nat) : ∀ (b : Nat), a ≤ b → pow2 a ≤ pow2 b := by
  intro b
  induction b with
  | zero =>
      intro h
      cases a with
      | zero => exact Nat.le_refl _
      | succ m => exact absurd h (Nat.not_succ_le_zero m)
  | succ k ih =>
      intro h
      cases (by omega : a ≤ k ∨ a = k + 1) with
      | inl hle =>
          have h1 := ih hle
          have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
          omega
      | inr heq =>
          subst heq
          exact Nat.le_refl _

/-- 2n ≤ 2^n — a doubling outstrips the stock it doubles. -/
theorem pow2_ge_double (n : Nat) : 2 * n ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_succ 0
  | succ k ih =>
      have h1 := pow2_ge_succ k
      have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
      omega

/-- **The tower, step one.** Glyphs < patterns: n < 2^n. -/
theorem tower_strict (n : Nat) : n < pow2 n := pow2_ge_succ n

/-- Gap lemma, difference form: for 1 ≤ a, d ≤ 2^(a+d) − 2^a. -/
theorem pow2_gap' (a d : Nat) (_h : 1 ≤ a) : d ≤ pow2 (a + d) - pow2 a := by
  induction d with
  | zero => omega
  | succ j ih =>
      have h1 : pow2 (a + (j + 1)) = 2 * pow2 (a + j) := pow2_succ (a + j)
      have h2 := pow2_pos (a + j)
      have h3 := pow2_mono a (a + j) (by omega)
      omega

/-- Gap lemma: for 1 ≤ a ≤ b, the powers of two grow by at least the count
between them — the seed of `U_min_frugal`. -/
theorem pow2_gap (a : Nat) : ∀ (b : Nat), 1 ≤ a → a ≤ b → b - a ≤ pow2 b - pow2 a := by
  intro b h1 h2
  have hd := pow2_gap' a (b - a) h1
  have hsym : pow2 b = pow2 (a + (b - a)) := by
    congr 1
    omega
  omega

/-! ## 1. The direct model: Terms, difference, stages, obstruction, MSS-N

Modeled on the terms given, not on counts. There is no outside viewer: `D` and
`Z` are part of the universe's own data, and no property of the universe is
defined by what a spectator could say about it. -/

/-- **The Ground.** An explicit carrier `X` of terms; the Primitive Difference
as a containerless comparison `D : X → X → R` valued in an arbitrary comparison
type `R`; and `Z : R → Prop`, the zero-test — what counts as "no difference".
Axioms kept minimal: self-comparison is zero and indiscernibility is symmetric.
Transitivity is deliberately NOT required: quotienting terms by `Z ∘ D` would
reintroduce a container (an equivalence class to hold things in). -/
structure Ground (R : Type) where
  X : Type
  D : X → X → R
  Z : R → Prop
  z_refl : ∀ x : X, Z (D x x)
  z_symm : ∀ x y : X, Z (D x y) → Z (D y x)

variable {R : Type}

/-- **A stage.** At a stage the universe has `glyphs` glyphs (indices `< glyphs`),
a report map `rep` sending each term to a saying — a finite list of glyph
indices — and a `need` map recording, for each term, what a correct report must
distinguish. `Q` carries the demands; `DecidableEq Q` makes "different demands"
a witnessed fact. -/
structure Stage (G : Ground R) (Q : Type) [DecidableEq Q] where
  glyphs : Nat
  rep : G.X → List (Fin glyphs)
  need : G.X → Q

/-- **Obstruction, witnessed.** A stage is obstructed when two terms with
different demands receive the same report: a fiber collision. This is a fact
about the grammar and the demands — no talk of elimination or construction yet. -/
def Obstruction (G : Ground R) {Q : Type} [DecidableEq Q] (st : Stage G Q) : Prop :=
  ∃ x y : G.X, st.rep x = st.rep y ∧ st.need x ≠ st.need y

/-- A stage is obstruction-free exactly when every demand difference shows up
as a report difference. -/
def ObstructionFree (G : Ground R) {Q : Type} [DecidableEq Q] (st : Stage G Q) : Prop :=
  ∀ x y : G.X, st.need x ≠ st.need y → st.rep x ≠ st.rep y

/-- A witnessed obstruction blocks obstruction-freeness. (The converse uses
classical logic and is omitted on purpose: we only ever need that a witness
kills the claim.) -/
theorem obstruction_blocks (G : Ground R) {Q : Type} [DecidableEq Q] (st : Stage G Q)
    (h : Obstruction G st) : ¬ ObstructionFree G st := by
  intro hfree
  cases h with
  | intro x h1 =>
    cases h1 with
    | intro y h2 =>
      exact hfree x y h2.2 h2.1

/-- Injectivity, stated locally so the file stays Mathlib-free. -/
def Injective {α β : Type} (f : α → β) : Prop := ∀ x y, f x = f y → x = y

/-- **Typed lifting.** A lift from stage `a` to stage `b` embeds the old glyph
stock into the new one, preserves every prior distinction at the level of
reports, and carries a partial retraction: on the image of the embedding it
returns `some e`; off the image it may return `none` — the NON_DESCENT marker. -/
structure Lift (G : Ground R) {Q : Type} [DecidableEq Q] (a b : Stage G Q) where
  embed : Fin a.glyphs → Fin b.glyphs
  embedInj : Injective embed
  preserves : ∀ x y : G.X, a.rep x ≠ a.rep y → b.rep x ≠ b.rep y
  retract : Fin b.glyphs → Option (Fin a.glyphs)
  retract_embed : ∀ e : Fin a.glyphs, retract (embed e) = some e

/-- NON_DESCENT: the retraction's off-image answer. A glyph of the bigger stock
that is not the image of an old glyph has no ancestor — the lift does not
descend there. -/
def NON_DESCENT {n : Nat} : Option (Fin n) := none

/-- **MSS-N, typed.** The self-speak of the universe at rung N is not a bare
count: it is a ladder of `N + 1` stages with a typed `Lift` between consecutive
rungs — embedding, retraction, preservation — plus the two schedule laws (floor
and cap) that make it a Rule-2 ladder. Those two laws are axioms of the model
(D13/D14), inherited here so the typed ladder and the schedule model stay
comparable. -/
structure MSS (G : Ground R) (Q : Type) [DecidableEq Q] (N : Nat) where
  stages : Fin (N + 1) → Stage G Q
  ground : (stages ⟨0, by omega⟩).glyphs = 0
  lift : ∀ n : Fin N, Lift G (stages (Fin.castSucc n)) (stages (Fin.succ n))
  liftFloor : ∀ n : Fin N,
    (stages (Fin.castSucc n)).glyphs + 1 ≤ (stages (Fin.succ n)).glyphs
  liftCap : ∀ n : Fin N,
    (stages (Fin.succ n)).glyphs ≤ pow2 (stages (Fin.castSucc n)).glyphs

/-- Every rung of a typed MSS carries the backlog floor: at least one pattern
per stock is un-nameable. Arithmetic of the stock, stated rung-wise. -/
theorem MSS_floor (G : Ground R) (Q : Type) [DecidableEq Q] (N : Nat) (m : MSS G Q N)
    (n : Fin (N + 1)) : 1 ≤ pow2 (m.stages n).glyphs - (m.stages n).glyphs := by
  have := tower_strict (m.stages n).glyphs
  omega

/-- Preservation along the ladder: everything distinguishable at rung `n` stays
distinguishable at rung `n+1`. Descent never loses a distinction. -/
theorem MSS_preserves (G : Ground R) (Q : Type) [DecidableEq Q] (N : Nat) (m : MSS G Q N)
    (n : Fin N) (x y : G.X)
    (h : (m.stages (Fin.castSucc n)).rep x ≠ (m.stages (Fin.castSucc n)).rep y) :
    (m.stages (Fin.succ n)).rep x ≠ (m.stages (Fin.succ n)).rep y :=
  (m.lift n).preserves x y h

/-- The retraction descends on the image: every old glyph recovers its ancestor. -/
theorem MSS_retract_embed (G : Ground R) (Q : Type) [DecidableEq Q] (N : Nat) (m : MSS G Q N)
    (n : Fin N) (e : Fin (m.stages (Fin.castSucc n)).glyphs) :
    (m.lift n).retract ((m.lift n).embed e) = some e :=
  (m.lift n).retract_embed e

/-! ## 2. The two rules as moves: eliminate (cost 0) vs. lift (cost ≥ 1)

Both rules are first-class. What follows is proved about them — not assumed:
renames are backlog-neutral (the backlog is a function of the stock alone);
eliminations shrink the stock and delete patterns but can never drive the
backlog to zero; lifts grow it. Revision 1's "Rule 1 is vacuous" is retired:
Rule 1 can fire; it cannot win. -/

/-- The backlog as a function of the glyph stock alone. -/
def UofS (S : Nat) : Nat := pow2 S - S

/-- The three moves. `rename` relabels glyphs within a stock (cost 0);
`eliminate` removes a glyph from the stock (cost 0); `lift k` adds k ≥ 1 fresh
glyphs. That a lift *costs* at least one fresh glyph is Rule 2 read as a cost
postulate — a modeling axiom (D14), not something derived below. -/
inductive Move
  | rename : Move
  | eliminate : Move
  | lift (k : Nat) : Move

/-- Cost of a move, in fresh glyphs. -/
def cost : Move → Nat
  | .rename => 0
  | .eliminate => 0
  | .lift k => k

/-- **Elimination floor.** After any amount of elimination — down to the empty
stock — the backlog never reaches zero. Cost-0 moves cannot discharge the
ground debt. -/
theorem eliminate_floor (S : Nat) : 1 ≤ UofS S := by
  have := tower_strict S
  show 1 ≤ pow2 S - S
  omega

/-- Elimination deletes structure: the pattern count drops. -/
theorem eliminate_loses_patterns (S : Nat) (h : 1 ≤ S) : pow2 (S - 1) < pow2 S := by
  have h1 : pow2 S = 2 * pow2 (S - 1) := by
    cases S with
    | zero => omega
    | succ k => rfl
  have h2 := pow2_pos (S - 1)
  omega

/-- Elimination reduces the counted backlog only by deleting structure — and
even the empty stock keeps the floor. -/
theorem eliminate_shrinks_backlog (S : Nat) (h : 1 ≤ S) : UofS (S - 1) ≤ UofS S := by
  have h1 : pow2 S = 2 * pow2 (S - 1) := by
    cases S with
    | zero => omega
    | succ k => rfl
  have h2 := pow2_pos (S - 1)
  show pow2 (S - 1) - (S - 1) ≤ pow2 S - S
  omega

/-- One lift-step (one fresh glyph into a stock of size ≥ 1) strictly deepens
the backlog. -/
theorem U_step_up (S : Nat) (h : 1 ≤ S) : UofS S < UofS (S + 1) := by
  have h1 : pow2 (S + 1) = 2 * pow2 S := pow2_succ S
  have h2 := pow2_ge_succ S
  show pow2 S - S < pow2 (S + 1) - (S + 1)
  omega

/-- **Lifts grow the backlog.** Any lift with k ≥ 1 fresh glyphs into a stock of
size ≥ 1 strictly deepens the debt. -/
theorem lift_grows_debt (S : Nat) (h1 : 1 ≤ S) : ∀ k, 1 ≤ k → UofS S < UofS (S + k) := by
  intro k
  induction k with
  | zero => intro h2; omega
  | succ j ih =>
      intro h2
      cases (by omega : j = 0 ∨ 1 ≤ j) with
      | inl h0 =>
          subst h0
          exact U_step_up S h1
      | inr hpos =>
          have hprev := ih (by omega)
          have hstep := U_step_up (S + j) (by omega)
          exact Nat.lt_trans hprev hstep

/-- **The honest Rule-1 verdict.** Every cost-0 move lands on some stock S, and
every stock S carries backlog ≥ 1: cost-0 moves can never empty the backlog.
What they can do is delete structure (`eliminate_loses_patterns`) and shrink the
counted debt at the price of the patterns deleted. -/
theorem cost0_cannot_win (S : Nat) : 1 ≤ UofS S := eliminate_floor S

/-! ## 3. The subset-naming schedule model

`Universe` below is NOT the general cosmos and its theorems are NOT a general
Genesis checksum. It is the family in which every lift's fresh glyphs name only
subsets of the existing stock — hence the cap `S (n+1) ≤ 2^(S n)`. A universe
facing, say, a three-way separation demand with a one-glyph stock `{a}` needs
two fresh glyphs (stock 3 > 2^1 = 2) and leaves this family: the cap is a
modeling axiom (D13), not a law. The forced-opening theorems below hold
conditional on it. -/

/-- **A subset-naming schedule**: a lift-only model of a universe in which fresh
glyphs name subsets of the existing stock.

  * `ground`   — rung 0 has no glyphs.
  * `lift_min` — Rule 2's cost: a lift adds at least one glyph (modeling axiom, D14).
  * `lift_cap` — subset-naming: fresh glyphs cannot outnumber the stock's subsets
                 (modeling axiom, D13). -/
structure Universe where
  S : Nat → Nat
  ground : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)

/-- The `{a}` counterexample, arithmetically: a one-glyph stock supports 2
patterns, but a three-way separation demand needs a 3-symbol alphabet — two
fresh glyphs — violating the cap. The schedule model excludes such universes
by construction (D13). -/
example : pow2 1 < 3 := by decide

/-- The frugal schedule: one glyph per lift, S(N) = N. -/
def frugal : Universe where
  S := fun n => n
  ground := rfl
  lift_min := fun _ => Nat.le_refl _
  lift_cap := pow2_ge_succ

theorem frugal_S (n : Nat) : frugal.S n = n := rfl

theorem frugal_lift (n : Nat) : frugal.S (n + 1) = frugal.S n + 1 := rfl

/-- The backlog at rung n of a schedule: `UofS` applied to the stock. -/
def U (u : Universe) (n : Nat) : Nat := UofS (u.S n)

/-- The ground stock carries one un-nameable pattern — an arithmetic fact about
`pow2 0 - 0`. Revision 2 no longer *identifies* this pattern with the Primitive
Difference D: D is the comparison of `Ground`, not a count. The identification
survives only as a recorded rhyme (D15). -/
theorem U_ground_one (u : Universe) : U u 0 = 1 := by
  show pow2 (u.S 0) - u.S 0 = 1
  rw [u.ground, pow2_zero]

/-- **Forced opening, I** — within the subset-naming family (conditional on
`lift_cap`, D13). The floor and the cap squeeze S(1). -/
theorem S_one_forced (u : Universe) : u.S 1 = 1 := by
  have hg : u.S 0 = 0 := u.ground
  have h1 : u.S 0 + 1 ≤ u.S 1 := u.lift_min 0
  have h2 : u.S 1 ≤ pow2 (u.S 0) := u.lift_cap 0
  have hp : pow2 (u.S 0) = 1 := by rw [u.ground, pow2_zero]
  omega

/-- **Forced opening, II** — within the subset-naming family (conditional on
`lift_cap`, D13). -/
theorem S_two_forced (u : Universe) : u.S 2 = 2 := by
  have hs1 : u.S 1 = 1 := S_one_forced u
  have h1 : u.S 1 + 1 ≤ u.S 2 := u.lift_min 1
  have h2 : u.S 2 ≤ pow2 (u.S 1) := u.lift_cap 1
  have hp : pow2 (u.S 1) = 2 := by rw [S_one_forced u, pow2_one]
  omega

/-- **Forced opening, III** — the first free choice, still inside the family:
S(3) is 3 (frugal) or 4 (one step toward greedy). Up to here, every schedule in
the family is the same schedule. -/
theorem S_three_range (u : Universe) : u.S 3 = 3 ∨ u.S 3 = 4 := by
  have hs2 : u.S 2 = 2 := S_two_forced u
  have h1 : u.S 2 + 1 ≤ u.S 3 := u.lift_min 2
  have h2 : u.S 3 ≤ pow2 (u.S 2) := u.lift_cap 2
  have hp : pow2 (u.S 2) = 4 := by rw [S_two_forced u, pow2_two]
  omega

/-- Stock counts never decrease along a schedule (append-onlyness of lifts). -/
theorem S_mono (u : Universe) (n : Nat) : u.S n ≤ u.S (n + 1) := by
  have := u.lift_min n
  omega

theorem S_ge_one (u : Universe) : ∀ n, 1 ≤ n → 1 ≤ u.S n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
      intro _
      cases (by omega : k = 0 ∨ 1 ≤ k) with
      | inl h0 =>
          subst h0
          have hg := u.ground
          have h1 := u.lift_min 0
          omega
      | inr hpos =>
          have h1 := ih (by omega)
          have h2 := u.lift_min k
          omega

/-- Every schedule's stock is at least the rung number (the floor, iterated). -/
theorem S_ge_id (u : Universe) : ∀ n, n ≤ u.S n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have h1 := ih
      have h2 := u.lift_min k
      omega

/-- **Frugality minimizes the backlog** (D16 — correcting revision 1's inverted
slogan). Every schedule's stock satisfies S(N) ≥ N, and 2^S − S is increasing
in S, so the frugal schedule's backlog is a pointwise lower bound. -/
theorem U_min_frugal (u : Universe) (n : Nat) : U frugal n ≤ U u n := by
  have h1 := S_ge_id u n
  show pow2 n - n ≤ pow2 (u.S n) - u.S n
  cases (by omega : n = 0 ∨ 1 ≤ n) with
  | inl h0 =>
      subst h0
      simp only [u.ground, pow2_zero]
      omega
  | inr hpos =>
      have h2 : 1 ≤ u.S n := S_ge_one u n hpos
      have h3 := pow2_gap n (u.S n) hpos h1
      have h4 := pow2_mono n (u.S n) h1
      omega

/-- **No schedule ever catches up** (within the family): for n ≥ 1 the backlog
strictly grows at every lift. What cost-0 moves add to this is the other
direction — they can shrink the counted debt, but never below the floor
(`eliminate_floor`). -/
theorem U_grows (u : Universe) (n : Nat) (hn : 1 ≤ n) : U u n < U u (n + 1) := by
  have hmin := u.lift_min n
  have hcap := u.lift_cap n
  have hmon := pow2_mono (u.S n + 1) (u.S (n + 1)) hmin
  have h2 := pow2_succ (u.S n)
  have h1 : pow2 (u.S n) ≤ U u (n + 1) := by
    show pow2 (u.S n) ≤ pow2 (u.S (n + 1)) - u.S (n + 1)
    omega
  have hA1 : 1 ≤ u.S n := S_ge_one u n hn
  show pow2 (u.S n) - u.S n < pow2 (u.S (n + 1)) - u.S (n + 1)
  omega

/-- At every rung whatsoever, at least one pattern is un-named. -/
theorem backlog_never_zero (u : Universe) (n : Nat) : 1 ≤ U u n := by
  have := tower_strict (u.S n)
  show 1 ≤ pow2 (u.S n) - u.S n
  omega

/-- **The frugal delta.** If a lift adds exactly one glyph, it adds exactly
`2^S(N) − 1` fresh un-nameables. Under maximal frugality the debt still grows —
just as slowly as the floor law allows. -/
theorem backlog_delta_general (u : Universe) (n : Nat) (h : u.S (n + 1) = u.S n + 1) :
    U u (n + 1) - U u n = pow2 (u.S n) - 1 := by
  show pow2 (u.S (n + 1)) - u.S (n + 1) - (pow2 (u.S n) - u.S n) = pow2 (u.S n) - 1
  rw [h, pow2_succ]
  have := pow2_ge_succ (u.S n)
  omega

theorem frugal_delta (n : Nat) : U frugal (n + 1) - U frugal n = pow2 n - 1 :=
  backlog_delta_general frugal n (frugal_lift n)

/-- The counting shadow of MSS-N for the schedule model: capacity
`pow2 (u.S n)`. The typed object is `MSS` in §1. -/
def MSScap (u : Universe) (n : Nat) : Nat := pow2 (u.S n)

theorem MSScap_gt_S (u : Universe) (n : Nat) : u.S n < MSScap u n := tower_strict _

theorem MSScap_backlog (u : Universe) (n : Nat) : 1 ≤ MSScap u n - u.S n :=
  backlog_never_zero u n

/-! ## 4. Naming, sayings, and the diagonal — with honest scope

What `diagonal` proves: for any stock s ≥ 1 and ANY map f assigning a saying —
each a `List (Fin s)`, a genuine saying over that stock, glyph indices < s — to
each pattern (indices < 2^s), some saying is missed. The witness is a list one
longer than the longest saying f names, built from glyph 0, which exists since
s ≥ 1.

What it does NOT prove (D14): that a fresh glyph is forced. The witness uses
only glyphs the stock already has — it is already sayable at this rung. The
floor law is Rule 2's cost, a modeling axiom. The diagonal is its kinship rhyme,
not its derivation. Under a bounded-length report grammar the failure takes the
other shape (bounded sayings s^L are eventually outnumbered by the 2^s patterns);
that counting remark is prose-only in this revision. -/

/-- Longest saying named among the first n patterns. -/
def maxLen {α : Type} (f : Nat → List α) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxLen f n) (f n).length

theorem maxLen_ge {α : Type} (f : Nat → List α) :
    ∀ (n i : Nat), i < n → (f i).length ≤ maxLen f n := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro i hi
      have he : maxLen f (k + 1) = max (maxLen f k) ((f k).length) := rfl
      cases (by omega : i < k ∨ i = k) with
      | inl hlt =>
          have h := ih i hlt
          omega
      | inr heq =>
          subst heq
          omega

theorem len_replicate {α : Type} (n : Nat) (a : α) : (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

/-- Totalize f into a Nat-indexed map (garbage `[]` off-domain). -/
def extend {s : Nat} (f : Fin (pow2 s) → List (Fin s)) : Nat → List (Fin s) :=
  fun i => if h : i < pow2 s then f ⟨i, h⟩ else []

/-- **The Diagonal Lemma (typed).** No naming map from the patterns of a stock
of s ≥ 1 glyphs covers all sayings over that stock; the witness is one glyph
longer than everything named. -/
theorem diagonal (s : Nat) (hs : 0 < s) (f : Fin (pow2 s) → List (Fin s)) :
    ∃ w : List (Fin s), ∀ p : Fin (pow2 s), f p ≠ w := by
  refine ⟨List.replicate (maxLen (extend f) (pow2 s) + 1) ⟨0, hs⟩, ?_⟩
  intro p heq
  have h0 : extend f p.val = f p := by
    unfold extend
    split
    · rfl
    · exact absurd (Fin.isLt p) ‹_›
  have h1 : (extend f p.val).length = maxLen (extend f) (pow2 s) + 1 := by
    rw [h0, heq, len_replicate]
  have h2 := maxLen_ge (extend f) (pow2 s) p.val (Fin.isLt p)
  omega

/-! ## 5. The greedy schedule -/

/-- The maximal in-family schedule: at every lift, name everything currently
unnamed, S(N+1) = 2^S(N). Ground → 1 → 2 → 4 → 16 → 65536 → 2^65536 → ... -/
def greedyS : Nat → Nat
  | 0 => 0
  | n + 1 => pow2 (greedyS n)

def greedy : Universe where
  S := greedyS
  ground := rfl
  lift_min := by
    intro n
    show greedyS n + 1 ≤ greedyS (n + 1)
    exact pow2_ge_succ (greedyS n)
  lift_cap := by
    intro n
    exact Nat.le_refl _

/-- The greedy backlog jump, in closed form: `2^(2^S) − 2·2^S + S`. -/
theorem greedy_delta (n : Nat) :
    U greedy (n + 1) - U greedy n
      = pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n := by
  have h1 : greedy.S (n + 1) = pow2 (greedyS n) := rfl
  have h2 : greedy.S n = greedyS n := rfl
  have h5 : 2 * pow2 (greedyS n) ≤ pow2 (pow2 (greedyS n)) :=
    pow2_ge_double (pow2 (greedyS n))
  have h6 : greedyS n ≤ pow2 (greedyS n) :=
    Nat.le_trans (Nat.le_succ (greedyS n)) (pow2_ge_succ (greedyS n))
  show pow2 (greedy.S (n + 1)) - greedy.S (n + 1)
      - (pow2 (greedy.S n) - greedy.S n)
      = pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n
  rw [h1, h2]
  omega

/-! ## 6. The ledgers, computed -/

/-- Frugal backlog, rungs 0..6: 1, 1, 2, 5, 12, 27, 58. -/
example : (List.range 7).map (fun n => U frugal n) = [1, 1, 2, 5, 12, 27, 58] := by
  decide

/-- Greedy backlog, rungs 0..3: 1, 1, 2, 12 — the deltas (1, 10) dwarf the
frugal deltas (0, 3) at the same rungs, consistent with `U_min_frugal`. -/
example : (List.range 4).map (fun n => U greedy n) = [1, 1, 2, 12] := by
  decide

#eval (List.range 10).map (fun n => U frugal n)   -- [1, 1, 2, 5, 12, 27, 58, 121, 248, 503]
#eval (List.range 6).map greedyS                  -- [0, 1, 2, 4, 16, 65536]
end
end Combined.GLM

namespace Combined.GenesisOriginal
section
/-!
# Jeremy's Insanity — Containerless Comparison, Obstructions, and Minimal Lifts (v0.9)

From-scratch formalization using core Lean 4 only (no Mathlib, no `sorry`,
no custom axioms). Constructed before inspecting existing repository Lean files.
-/



universe u v w r s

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

/-- Dynamic need obstruction (Prompt 3.1): two states match on both current
    reports and current needs yet require distinct target needs after action `act`. -/
structure DynamicNeedObstruction {X : Type u} {A : Type v} {P : Type w} {Y : Type w}
    (sys : DynamicSystem X A P) (need : X → Y) where
  x : X
  y : X
  act : A
  sameNow : sys.rep x = sys.rep y
  sameNeedNow : need x = need y
  diffNeedNext : need (sys.step x act) ≠ need (sys.step y act)

/-- A dynamic need obstruction rules out any next-step decoder based solely on
    the current report and action. -/
theorem no_static_next_need_decoder {X : Type u} {A : Type v} {P : Type w} {Y : Type w}
    {sys : DynamicSystem X A P} {need : X → Y}
    (obs : DynamicNeedObstruction sys need) :
    ¬ ∃ dec : P → A → Y, ∀ s a, dec (sys.rep s) a = need (sys.step s a) := by
  rintro ⟨dec, hDec⟩
  apply obs.diffNeedNext
  rw [← hDec obs.x obs.act, ← hDec obs.y obs.act, obs.sameNow]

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
    * requires zero-cost steps (`addedGlyphs = 0`) to add no non-embedded expressions (`zeroCost_surj`),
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
  zeroCost_surj : addedGlyphs = 0 → Function.Surjective embed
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

private theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) : ∀ a b : U, a = b := by
  subst hU
  intro a b
  cases a; cases b; rfl

private theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB
  exact Bool.noConfusion

/-- Prompt 5 (Batch 2 Instance 1): `zeroCost_surj` blocks smuggled `Unit → Bool`
    capacity at zero added glyph cost. -/
theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage.{0, 0} X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hZero⟩
  have hSurj := l.zeroCost_surj hZero
  rcases hSurj (cast hS'.symm true) with ⟨e₁, he₁⟩
  rcases hSurj (cast hS'.symm false) with ⟨e₂, he₂⟩
  have hEqExpr : e₁ = e₂ := subsingleton_of_eq_unit hS e₁ e₂
  rw [hEqExpr, he₂] at he₁
  exact cast_true_ne_false hS' he₁.symm

/-- Codex Prompt 5: `zeroCost_surj` blocks extending `E` to `E ⊕ (E × Y)` at zero added
    glyph cost whenever `E` and `Y` are inhabited, because `Sum.inl` misses `Sum.inr (e₀, y₀)`. -/
theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E : Type u} {Y : Type w}
    (e₀ : E) (y₀ : Y) :
    ¬ Function.Surjective (Sum.inl : E → E ⊕ (E × Y)) := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

/-- Rule 1 (`addedGlyphs = 0`) remains genuinely inhabited under `zeroCost_surj`
    and `forget_rep` when unused existing stage capacity is put to work. -/
theorem rule1_elimination_nonvacuous :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ (∀ x y : Bool, S'.rep x = S'.rep y → x = y) := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => by
      constructor
      · intro h
        injection h with hEq
        exact hEq.symm
      · intro h
        subst h
        rfl
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

/-- Refutation of Prompt 5/9 `repCompat`: forcing `S'.rep x = l.embed (S.rep x)`
    prevents any lift `l` from resolving an existing static obstruction on `S`. -/
theorem repCompat_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ (∀ x y, S'.rep x = S'.rep y → need x = need y) := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

/-- External resolution condition (Codex Prompt 9): fixed independently of `ExtensionClass`
    so callers cannot override `resolves` to `True` or `False`. -/
def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

/-- Permitted extensions at a given stage for demand `need : X → Y`. -/
structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

/-- Negative control (Codex Prompt 9): with external `Resolves`, no `ExtensionClass` can
    treat a constant `Unit` report on `Bool` as resolving `id`. -/
theorem resolves_blocks_constant_report_on_bool :
    ¬ Resolves (id : Bool → Bool) { glyphCount := 1, Expr := Unit, rep := fun _ : Bool => () } := by
  intro hRes
  exact Bool.noConfusion (hRes false true rfl)

/-- Jeremy's Two Laws plus an explicit `stuck` outcome when no admissible
    finite resolution exists under `C`. -/
inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass.{u, v, w} X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ Resolves need S')

/-- `eliminate` rules out `minimalLift` for the same `(S, need, C)`. -/
theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  omega

/-- `stuck` rules out both `eliminate` and `minimalLift`. -/
theorem stuck_not_resolvable {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    (hStuck : ∀ (S' : Stage.{u, v} X) (l : LawfulLift S S'), C.Admissible S' l → ¬ Resolves need S')
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁) : False :=
  hStuck S₁ l₁ ha₁ hr₁

/-- Any `minimalLift` witness rules out zero-cost admissible resolutions. -/
theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  omega

/-- Any two minimal admissible resolving lifts share the same unique minimal cost. -/
theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass.{u, v, w} X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ l₂.addedGlyphs := min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ l₁.addedGlyphs := min₂ S₁ l₁ ha₁ hr₁
  omega

/-- Countable witness tower `S(0), S(1), ...` with cumulative glyph tally `g(N)`. -/
structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

/-! ## 3b. Finite Capacity Pigeonhole and Internal Cantor Driver (Prompts 4 & 7) -/

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i
    else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)),
      findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by simp [findHit] at h
  | k + 1, hk, i, h => by
    simp only [findHit] at h
    split at h
    · injection h with hEq
      subst hEq
      assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h, i, hi => by
    simp only [findHit] at h
    split at h
    · contradiction
    · next hNe =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hLt | hEq
      · exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      · have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq
        subst hIdx
        exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if hLt : y.val < lastVal.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by
    have hyLt : y.val < n + 1 := y.isLt
    have hNe : y.val ≠ lastVal.val := fun hv => hy (Fin.ext hv)
    omega⟩

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  have hn1 : y₁.val ≠ lastVal.val := fun hv => hy₁ (Fin.ext hv)
  have hn2 : y₂.val ≠ lastVal.val := fun hv => hy₂ (Fin.ext hv)
  apply Fin.ext
  unfold shrinkVal at hVal
  split at hVal <;> split at hVal <;> simp at hVal <;> omega

/-- Constructive finite pigeonhole principle on `Fin (n + 1) → Fin n`. -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => absurd (f ⟨0, by decide⟩).isLt (by omega)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hSearch : findHit f lastVal (n + 1) (Nat.le_refl (n + 1)) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, ?_, findHit_some f lastVal (n + 1) (Nat.le_refl _) i hSearch⟩
      intro hEq
      have hVal := congrArg Fin.val hEq
      have hiLt : i.val < n + 1 := i.isLt
      simp [Fin.castSucc, lastIdx] at hVal
      omega
    | none =>
      have hAvoid : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := fun i =>
        findHit_none f lastVal (n + 1) (Nat.le_refl _) hSearch i i.isLt
      let shrink (i : Fin (n + 1)) : Fin n :=
        shrinkVal lastVal (f i.castSucc) (hAvoid i)
      rcases fin_pigeonhole shrink with ⟨i, j, hNe, hEqShrink⟩
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro hEq
        exact hNe (Fin.ext (by
          have hv := congrArg Fin.val hEq
          simpa [Fin.castSucc] using hv))
      · exact shrinkVal_inj (hAvoid i) (hAvoid j) hEqShrink

/-- When demands outnumber bounded stage capacity (`n + 1 > n`), any report map
    exhibits an explicit `Obstruction` and admits no report-only decoder. -/
theorem bounded_capacity_forces_obstruction {n : Nat} (rep : Fin (n + 1) → Fin n) :
    (∃ _ : Obstruction (ReportTask.mk rep id), True) ∧
    ¬ Eliminable (ReportTask.mk rep id) := by
  rcases fin_pigeonhole rep with ⟨i, j, hNe, hEq⟩
  have obs : Obstruction (ReportTask.mk rep id) :=
    { x := i, y := j, sameRep := hEq, diffNeed := hNe }
  exact ⟨⟨obs, trivial⟩, not_eliminable_of_obstruction obs⟩

/-- Expressive capacity envelope: `S.Expr` injects into `Fin (cap S.glyphCount)`
    so `k ≥ 1` steps cannot smuggle infinite uncounted expressions. -/
def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

/-- Separating `m` demands requires stage capacity `cap S'.glyphCount ≥ m`. -/
theorem capacity_lower_bound_of_resolves {m : Nat} {cap : Nat → Nat}
    {S' : Stage.{0, v} (Fin m)} (hCap : HasCapacity cap S')
    (hRes : ∀ x y : Fin m, S'.rep x = S'.rep y → x = y) :
    m ≤ cap S'.glyphCount := by
  if hLe : m ≤ cap S'.glyphCount then
    exact hLe
  else
    rcases hCap with ⟨code, hInj⟩
    let c := cap S'.glyphCount
    let f : Fin (c + 1) → Fin c := fun i => code (S'.rep ⟨i.val, by omega⟩)
    rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
    have hRep : S'.rep ⟨i.val, by omega⟩ = S'.rep ⟨j.val, by omega⟩ := hInj hEq
    have hFin : (⟨i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := hRes _ _ hRep
    have hVal : (⟨i.val, by omega⟩ : Fin m).val = (⟨j.val, by omega⟩ : Fin m).val :=
      congrArg Fin.val hFin
    exact absurd (Fin.ext hVal : i = j) hNe

/-- Internal Cantor diagonal step (Prompt 7): no stage expression space `P`
    can classify all Boolean predicates `P → Bool` over itself. -/
theorem cantor_no_surjection {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g := by
  refine ⟨fun p => !(f p p), ?_⟩
  intro p hEq
  have hAt := congrFun hEq p
  cases hp : f p p <;> simp [hp] at hAt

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

/-- Common observable core extracted from two mutually coherent observers
    without an outside viewer. -/
def SharedCore {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) : Type (max u v) :=
  { pq : P₁ × P₂ // t.r12 pq.1 = some pq.2 }

theorem sharedCore_fst_inj {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂) :
    Function.Injective (fun c : SharedCore t => c.val.1) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  rw [h1] at h2
  injection h2 with hq
  subst hq
  rfl

theorem sharedCore_snd_inj {P₁ : Type u} {P₂ : Type v} {t : PartialTranslation P₁ P₂}
    (hc : Coherent t) :
    Function.Injective (fun c : SharedCore t => c.val.2) := by
  rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ hEq
  dsimp at hEq
  subst hEq
  have hp : p₁ = p₂ := coherent_r12_inj hc h1 h2
  subst hp
  rfl

/-- Batch 2 Prompt 8 (`P₁ = Unit`, `P₂ = Bool`, `r12 () = some false`, `r21 true = none`):
    satisfies partial-core coherence (`Coherent t`), failing only total alignment on `true`. -/
theorem partial_coherent_non_total_example :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false
        r21 := fun b => if b then none else some () }
    Coherent t ∧ t.r21 true = none := by
  refine ⟨?_, rfl⟩
  intro p q
  cases p
  cases q <;> simp

/-- Batch 3 Prompt 8: even when `r12` is total and injective and a round trip
    passes at `false`, collapsing `r21` onto `false` breaks full `Coherent`. -/
theorem r12_inj_with_r21_collapse_not_coherent :
    let t : PartialTranslation Bool Bool :=
      { r12 := some, r21 := fun _ => some false }
    Function.Injective t.r12 ∧
    (t.r12 false = some false ∧ t.r21 false = some false) ∧
    ¬ Coherent t := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro a b hEq
    injection hEq
  · intro hc
    have hEq : (false : Bool) = true :=
      coherent_r21_inj (q₁ := false) (q₂ := true) (p := false) hc rfl rfl
    exact Bool.noConfusion hEq

/-- Joint translation identification relation induced by `PartialTranslation`. -/
def TransIdent {P₁ : Type u} {P₂ : Type v} (t : PartialTranslation P₁ P₂)
    (p : P₁) (q : P₂) : Prop :=
  t.r12 p = some q ∨ t.r21 q = some p

/-- Bidirectional partial-matching condition on an arbitrary pair relation `J`. -/
def PartialMatching {P₁ : Type u} {P₂ : Type v} (J : P₁ → P₂ → Prop) : Prop :=
  (∀ p q q', J p q → J p q' → q = q') ∧
  (∀ p p' q, J p q → J p' q → p = p')

/-- Codex Prompt 8: a common carrier `(C, i₁, i₂)` with injective maps equating every pair
    in `TransIdent t` forces `TransIdent t` to be a partial matching. -/
theorem common_carrier_requires_partial_matching
    {P₁ : Type u} {P₂ : Type v} {C : Type w}
    (t : PartialTranslation P₁ P₂)
    (i₁ : P₁ → C) (i₂ : P₂ → C)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (hCompat : ∀ p q, TransIdent t p q → i₁ p = i₂ q) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    apply hi₂
    rw [← hCompat p q hq, ← hCompat p q' hq']
  · intro p p' q hp hp'
    apply hi₁
    rw [hCompat p q hp, hCompat p' q hp']

/-- Bidirectional partial-bijection coherence yields `PartialMatching (TransIdent t)`. -/
theorem coherent_implies_partial_matching {P₁ : Type u} {P₂ : Type v}
    {t : PartialTranslation P₁ P₂} (hc : Coherent t) :
    PartialMatching (TransIdent t) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hq hq'
    have hr1 : t.r21 q = some p := by
      rcases hq with h12 | h21
      · exact (hc p q).mp h12
      · exact h21
    have hr2 : t.r21 q' = some p := by
      rcases hq' with h12 | h21
      · exact (hc p q').mp h12
      · exact h21
    exact coherent_r21_inj hc hr1 hr2
  · intro p p' q hp hp'
    have hf1 : t.r12 p = some q := by
      rcases hp with h12 | h21
      · exact h12
      · exact (hc p q).mpr h21
    have hf2 : t.r12 p' = some q := by
      rcases hp' with h12 | h21
      · exact h12
      · exact (hc p' q).mpr h21
    exact coherent_r12_inj hc hf1 hf2

/-- Codex Prompt 8 countermodel (`() ↦ some false`, `true ↦ some ()`):
    the forward-backward check passes at `((), false)`, yet `TransIdent t` fails
    `PartialMatching` because both `false` and `true` map to `()`. -/
theorem asymmetric_collapse_fails_partial_matching :
    let t : PartialTranslation Unit Bool :=
      { r12 := fun _ => some false, r21 := fun _ => some () }
    (t.r12 () = some false ∧ t.r21 false = some ()) ∧
    ¬ PartialMatching (TransIdent t) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro hMatch
  have hEq : (false : Bool) = true :=
    hMatch.1 () false true (Or.inl rfl) (Or.inr rfl)
  exact Bool.noConfusion hEq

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

/-- Adjacent boundary differences along a 3-vertex path `v₀ — v₁ — v₂` over `Bool` (`ℤ/2ℤ`). -/
def pathDiff (f : Fin 3 → Bool) : Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2))

/-- Batch 3 Prompt 10: boundary differences determine a 0-cochain on the 3-path
    uniquely once one global 1-bit offset (`f 0`) is fixed. -/
theorem path_cochain_determined_by_diff_and_offset {f g : Fin 3 → Bool}
    (hDiff : pathDiff f = pathDiff g)
    (hOff : f 0 = g 0) :
    ∀ i : Fin 3, f i = g i := by
  have h1 : f 1 = g 1 := by
    have hf01 : Bool.xor (f 0) (f 1) = Bool.xor (g 0) (g 1) :=
      congrArg Prod.fst hDiff
    cases hf0 : f 0 <;> cases hg0 : g 0 <;>
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    simp_all
  have h2 : f 2 = g 2 := by
    have hf12 : Bool.xor (f 1) (f 2) = Bool.xor (g 1) (g 2) :=
      congrArg Prod.snd hDiff
    cases hf1 : f 1 <;> cases hg1 : g 1 <;>
    cases hf2 : f 2 <;> cases hg2 : g 2 <;>
    simp_all
  intro i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => exact hOff
  | 1 => exact h1
  | 2 => exact h2
  | k + 3 => omega

/-! ## 5b. Sender-View Conflict Graph Exceeding Fiber Bound `K` (Codex Prompt 10) -/

/-- Conflict graph induced on sender views `H` by pairs `(x, y)` sharing report `q`
    and needing different answers `f`. -/
def ViewConflict {X : Type u} {P : Type v} {H : Type w} {Y : Type r}
    (q : X → P) (h : X → H) (f : X → Y) (u v : H) : Prop :=
  ∃ x y : X, h x = u ∧ h y = v ∧ q x = q y ∧ f x ≠ f y

/-- Tag map `c : H → T` that separates every `q`-colliding pair with unequal `f`. -/
def ValidViewTag {X : Type u} {P : Type v} {H : Type w} {Y : Type r} {T : Type s}
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) : Prop :=
  ∀ x y : X, q x = q y → c (h x) = c (h y) → f x = f y

/-- Exact equivalence between valid sender-view tags and proper colorings of `ViewConflict`. -/
theorem validViewTag_iff_proper_coloring {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} {T : Type s} [DecidableEq Y]
    (q : X → P) (h : X → H) (f : X → Y) (c : H → T) :
    ValidViewTag q h f c ↔ ∀ u v : H, ViewConflict q h f u v → c u ≠ c v := by
  constructor
  · intro hValid u v ⟨x, y, hx, hy, hq, hf⟩ hcu
    apply hf
    apply hValid x y hq
    rw [hx, hy, hcu]
  · intro hCol x y hq hch
    if hf : f x = f y then
      exact hf
    else
      exact False.elim (hCol (h x) (h y) ⟨x, y, rfl, rfl, hq, hf⟩ hch)

/-- A self-loop in `ViewConflict` blocks valid view-only tagging at every finite tag budget. -/
theorem view_conflict_self_loop_blocks_all_tags {X : Type u} {P : Type v} {H : Type w}
    {Y : Type r} (q : X → P) (h : X → H) (f : X → Y) {u : H}
    (hLoop : ViewConflict q h f u u) :
    ¬ ∃ (T : Type s) (c : H → T), ValidViewTag q h f c := by
  rintro ⟨T, c, hValid⟩
  rcases hLoop with ⟨x, y, hx, hy, hq, hf⟩
  apply hf
  apply hValid x y hq
  rw [hx, hy]

inductive SenderState where
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

inductive SenderView where
  | u | v | w
  deriving DecidableEq

def senderQ : SenderState → Bool
  | .s0 | .s1 | .s2 => false
  | .s3 | .s4 => true

def senderH : SenderState → SenderView
  | .s0 => .u
  | .s1 => .v
  | .s2 => .w
  | .s3 => .v
  | .s4 => .w

def senderF : SenderState → Bool
  | .s0 => false
  | .s1 => true
  | .s2 => true
  | .s3 => false
  | .s4 => true

/-- Codex Prompt 10 witness (`K = 2` vs chromatic number `3`): every `senderQ`-fiber has at most
    `2` target values (`Bool`), yet `ViewConflict` forms a triangle `{u, v, w}`, blocking every
    2-tag view encoder `c : SenderView → Bool` while `3` tags (`id`) resolve `senderF`. -/
theorem sender_view_k2_needs_three_tags :
    (¬ ∃ c : SenderView → Bool, ValidViewTag senderQ senderH senderF c) ∧
    ValidViewTag senderQ senderH senderF id := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have huv : c .u ≠ c .v := fun hEq =>
      Bool.noConfusion (hc .s0 .s1 rfl hEq)
    have huw : c .u ≠ c .w := fun hEq =>
      Bool.noConfusion (hc .s0 .s2 rfl hEq)
    have hvw : c .v ≠ c .w := fun hEq =>
      Bool.noConfusion (hc .s3 .s4 rfl hEq)
    cases hcu : c .u <;> cases hcv : c .v <;> cases hcw : c .w <;> simp_all
  · intro x y hq hch
    cases x <;> cases y <;> simp [senderQ, senderH, senderF] at hq hch ⊢

/-! ## 6. Multi-Observer Bundles and 3-Patch Cocycle Monodromy (Self-Prompt 1) -/

/-- A finite indexed family of pattern-makers comparing items from `X`. -/
structure ObserverFamily (X : Type u) (n : Nat) (P : Fin n → Type v) where
  rep : (i : Fin n) → X → P i

def JointRep {X : Type u} {n : Nat} {P : Fin n → Type v}
    (F : ObserverFamily X n P) (x : X) : (i : Fin n) → P i :=
  fun i => F.rep i x

def JointAdequate {X : Type u} {n : Nat} {P : Fin n → Type v} {Y : Type w}
    (F : ObserverFamily X n P) (need : X → Y) : Prop :=
  ∀ x y, JointRep F x = JointRep F y → need x = need y

private def obsRep (i : Fin 2) (x : Fin 3) : Bool :=
  match i.val, x.val with
  | 0, 2 => true
  | 0, _ => false
  | _, 0 => false
  | _, _ => true

private def obsNeed (x : Fin 3) : Bool :=
  match x.val with
  | 1 => true
  | _ => false

private def jointFam : ObserverFamily (Fin 3) 2 (fun _ => Bool) :=
  { rep := obsRep }

/-- Coalition adequacy: each observer individually fails via an explicit static
    `Obstruction`, while the joint product tuple resolves `need` cleanly. -/
theorem joint_adequate_while_each_observer_obstructed :
    (∀ i : Fin 2, ∃ _ : Obstruction (ReportTask.mk (jointFam.rep i) obsNeed), True) ∧
    JointAdequate jointFam obsNeed := by
  refine ⟨?_, ?_⟩
  · intro i
    have h01 : i = 0 ∨ i = 1 := by
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases h01 with rfl | rfl
    · exact ⟨{ x := 0, y := 1, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
    · exact ⟨{ x := 1, y := 2, sameRep := rfl, diffNeed := Bool.noConfusion }, trivial⟩
  · intro x y hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    rcases x with ⟨kx, hkx⟩
    rcases y with ⟨ky, hky⟩
    match kx, ky with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 1, 0 => exact absurd h1 Bool.noConfusion
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact absurd h0 Bool.noConfusion
    | _ + 3, _ | _, _ + 3 => omega

/-- Three-way cocycle consistency over partial translations using `Option.bind`. -/
def TripleCoherent {P₁ : Type u} {P₂ : Type v} {P₃ : Type w}
    (t12 : PartialTranslation P₁ P₂)
    (t23 : PartialTranslation P₂ P₃)
    (t31 : PartialTranslation P₃ P₁) : Prop :=
  ∀ p : P₁, Option.bind (Option.bind (t12.r12 p) t23.r12) t31.r12 = some p

/-- Three pairwise `Coherent` observers can still exhibit a non-trivial +1 mod 3
    monodromy that violates `TripleCoherent`. -/
theorem pairwise_coherent_triple_monodromy_fails :
    let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
    let t31 : PartialTranslation (Fin 3) (Fin 3) :=
      { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
    Coherent t12 ∧ Coherent t23 ∧ Coherent t31 ∧ ¬ TripleCoherent t12 t23 t31 := by
  let t12 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t23 : PartialTranslation (Fin 3) (Fin 3) := { r12 := some, r21 := some }
  let t31 : PartialTranslation (Fin 3) (Fin 3) :=
    { r12 := fun i => some ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      r21 := fun j => some ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro p q; constructor <;> intro h <;> injection h with hEq <;> rw [hEq]
  · intro p q
    rcases p with ⟨kp, hkp⟩
    rcases q with ⟨kq, hkq⟩
    match kp, kq with
    | 0, 0 | 0, 1 | 0, 2
    | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 => simp
    | _ + 3, _ | _, _ + 3 => omega
  · intro hTrip
    have h0 := hTrip 0
    simp [Option.bind] at h0

/-- Any carrier quotient forced to respect the cyclic +1 mod 3 monodromy
    collapses all three elements onto one value. -/
theorem triple_monodromy_forces_collapse {C : Type u} (q : Fin 3 → C)
    (hStep : ∀ i : Fin 3, q ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = q i) :
    q 0 = q 1 ∧ q 1 = q 2 := by
  have h01 : q 1 = q 0 := hStep 0
  have h12 : q 2 = q 1 := hStep 1
  exact ⟨h01.symm, h12.symm⟩

/-- Nemotron Prompt 1b (dual carrier check, requiring inhabited witness `c : C`):
    no inhabited carrier `C` admits strictly commuting embeddings `e₁, e₂, e₃`
    into the cyclic +1 mod 3 monodromy. -/
theorem triple_monodromy_no_inhabited_carrier {C : Type u} (c : C) (e₁ e₂ e₃ : C → Fin 3)
    (h12 : ∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x))
    (h23 : ∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x))
    (h31 : ∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
      some (e₁ x)) : False := by
  have he12 : e₁ c = e₂ c := by injection h12 c
  have he23 : e₂ c = e₃ c := by injection h23 c
  have he31 : (⟨((e₃ c).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = e₁ c := by
    injection h31 c
  have hVal := congrArg Fin.val he31
  rw [← he23, ← he12] at hVal
  rcases hEc : e₁ c with ⟨k, hk⟩
  rw [hEc] at hVal
  match k with
  | 0 | 1 | 2 => simp at hVal
  | _ + 3 => omega

/-- Without `c : C`, `C = Empty` vacuously satisfies every commuting equation. -/
theorem empty_carrier_vacuously_commutes :
    ∃ (e₁ e₂ e₃ : Empty → Fin 3),
      (∀ x, (some (e₁ x) : Option (Fin 3)) = some (e₂ x)) ∧
      (∀ x, (some (e₂ x) : Option (Fin 3)) = some (e₃ x)) ∧
      (∀ x, (some ⟨((e₃ x).val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Option (Fin 3)) =
        some (e₁ x)) :=
  ⟨Empty.elim, Empty.elim, Empty.elim,
   fun x => Empty.elim x, fun x => Empty.elim x, fun x => Empty.elim x⟩

/-! ## 7. Adaptive Interaction Horizons and Irreversible Disturbance (Self-Prompt 2) -/

/-- Recursive finite-depth report indistinguishability (`t = 0` is trivial;
    `t + 1` matches current report and all post-action trees of depth `t`). -/
def SameReportTree {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) : Nat → X → X → Prop
  | 0, _, _ => True
  | t + 1, x, y => sys.rep x = sys.rep y ∧ ∀ a : A, SameReportTree sys t (sys.step x a) (sys.step y a)

/-- An adaptive strategy of depth `t`: at depth `0` decides an answer from the
    current report; at depth `t + 1` applies an action and branches on observed report. -/
inductive AdaptiveStrategy (A : Type v) (P : Type w) (Y : Type r) : Nat → Type (max v w r) where
  | decide (ans : P → Y) : AdaptiveStrategy A P Y 0
  | act {t : Nat} (a : A) (next : P → AdaptiveStrategy A P Y t) : AdaptiveStrategy A P Y (t + 1)

def evalStrategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) : {t : Nat} → AdaptiveStrategy A P Y t → X → Y
  | 0, .decide ans, x => ans (sys.rep x)
  | _ + 1, .act a next, x => evalStrategy sys (next (sys.rep x)) (sys.step x a)

/-- Any two states with identical depth-`t + 1` report trees receive identical
    outputs from every depth-`t` adaptive strategy. -/
theorem sameReportTree_blinds_strategy {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) :
    ∀ {t : Nat} (s : AdaptiveStrategy A P Y t) {x y : X},
      SameReportTree sys (t + 1) x y → evalStrategy sys s x = evalStrategy sys s y
  | _, .decide _, _, _, hTree => by
    simp only [evalStrategy]
    rw [hTree.1]
  | _, .act a next, _, y, hTree => by
    rcases hTree with ⟨hRep, hNext⟩
    simp only [evalStrategy]
    rw [hRep]
    exact sameReportTree_blinds_strategy sys (next (sys.rep y)) (hNext a)

/-- Open-loop report trajectory along an action list `actions : List A`. -/
def obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) (x : X) : List A → List P
  | [] => [sys.rep x]
  | a :: rest => sys.rep x :: obsTrajectory sys (sys.step x a) rest

/-- Depth-`(t + 1)` report-tree equivalence coincides with matching open-loop
    trajectories across all action sequences of length `≤ t`. -/
theorem sameReportTree_iff_obsTrajectory {X : Type u} {A : Type v} {P : Type w}
    (sys : DynamicSystem X A P) :
    ∀ (t : Nat) (x y : X),
      SameReportTree sys (t + 1) x y ↔
        ∀ actions : List A, actions.length ≤ t →
          obsTrajectory sys x actions = obsTrajectory sys y actions
  | 0, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons _ _ => simp at hLen
    · intro hAll
      refine ⟨?_, fun _ => trivial⟩
      have hNil := hAll [] (Nat.zero_le 0)
      simp only [obsTrajectory, List.cons.injEq] at hNil
      exact hNil.1
  | t + 1, x, y => by
    constructor
    · intro hTree actions hLen
      cases actions with
      | nil => simp [obsTrajectory, hTree.1]
      | cons a rest =>
        simp only [obsTrajectory, List.cons.injEq]
        have hRest : SameReportTree sys (t + 1) (sys.step x a) (sys.step y a) := hTree.2 a
        have hTail :=
          (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mp
            hRest rest (by simpa using hLen)
        exact ⟨hTree.1, hTail⟩
    · intro hAll
      refine ⟨?_, ?_⟩
      · have hNil := hAll [] (Nat.zero_le _)
        simp only [obsTrajectory, List.cons.injEq] at hNil
        exact hNil.1
      · intro a
        apply (sameReportTree_iff_obsTrajectory sys t (sys.step x a) (sys.step y a)).mpr
        intro rest hLen
        have hCons := hAll (a :: rest) (by simpa using Nat.succ_le_succ hLen)
        simp only [obsTrajectory, List.cons.injEq] at hCons
        exact hCons.2

def horizonSys (T : Nat) : DynamicSystem (Bool × Nat) Unit Bool where
  rep  := fun s => if T + 1 ≤ s.2 then s.1 else false
  step := fun s _ => (s.1, s.2 + 1)

private theorem horizonSys_sameReportTree (T : Nat) :
    ∀ (d k : Nat), d + k ≤ T + 1 →
      SameReportTree (horizonSys T) d (false, k) (true, k)
  | 0, _, _ => trivial
  | d + 1, k, h => by
    have hNot : ¬ (T + 1 ≤ k) := by omega
    refine ⟨by simp [horizonSys, hNot], ?_⟩
    intro _
    exact horizonSys_sameReportTree T d (k + 1) (by omega)

def runUnitsAndRead : (d : Nat) → AdaptiveStrategy Unit Bool Bool d
  | 0 => .decide id
  | d + 1 => .act () (fun _ => runUnitsAndRead d)

private theorem runUnitsAndRead_eval (T : Nat) :
    ∀ (d : Nat) (b : Bool) (k : Nat),
      evalStrategy (horizonSys T) (runUnitsAndRead d) (b, k) =
        if T + 1 ≤ k + d then b else false
  | 0, b, k => by simp [runUnitsAndRead, evalStrategy, horizonSys]
  | d + 1, b, k => by
    have ih := runUnitsAndRead_eval T d b (k + 1)
    have hStep : (horizonSys T).step (b, k) () = (b, k + 1) := rfl
    simp only [runUnitsAndRead, evalStrategy]
    rw [hStep, ih]
    have hArith : k + 1 + d = k + (d + 1) := by omega
    rw [hArith]

/-- Strict horizon separation: at horizon `T`, all depth-`≤ T` adaptive strategies
    are blinded between `(false, 0)` and `(true, 0)`, whereas depth `T + 1` separates them. -/
theorem strict_horizon_separation (T : Nat) :
    SameReportTree (horizonSys T) (T + 1) (false, 0) (true, 0) ∧
    ∃ s : AdaptiveStrategy Unit Bool Bool (T + 1),
      evalStrategy (horizonSys T) s (false, 0) = false ∧
      evalStrategy (horizonSys T) s (true, 0) = true := by
  refine ⟨horizonSys_sameReportTree T (T + 1) 0 (by omega), ⟨runUnitsAndRead (T + 1), ?_, ?_⟩⟩
  · rw [runUnitsAndRead_eval]; simp
  · rw [runUnitsAndRead_eval]; simp

/-- Measurement choices for discrete complementarity: `mZ` measures the first bit
    while collapsing the second; `mX` measures the second bit while collapsing the first. -/
inductive MeasAct where
  | mZ
  | mX

def compSys : DynamicSystem (Bool × Bool × Option Bool) MeasAct (Option Bool) where
  rep  := fun s => s.2.2
  step := fun s a => match a with
    | .mZ => (s.1, false, some s.1)
    | .mX => (false, s.2.1, some s.2.1)

/-- Irreversible disturbance no-go theorem: no adaptive strategy of any depth `t`
    recovers both complementary bits `(z, x)` from one prepared state `(z, x, none)`. -/
theorem no_adaptive_strategy_recovers_both_complementary_bits
    (t : Nat) (s : AdaptiveStrategy MeasAct (Option Bool) (Bool × Bool) t) :
    ¬ (∀ z x : Bool, evalStrategy compSys s (z, x, none) = (z, x)) := by
  intro hAll
  cases s with
  | decide ans =>
    have h00 := hAll false false
    have h01 := hAll false true
    simp only [evalStrategy, compSys] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | act a next =>
    cases a with
    | mZ =>
      have h00 := hAll false false
      have h01 := hAll false true
      simp only [evalStrategy, compSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | mX =>
      have h00 := hAll false false
      have h10 := hAll true false
      simp only [evalStrategy, compSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)

/-- A single copy of `compSys` resolves either single observable cleanly at horizon `1`. -/
def measureFirstBit : AdaptiveStrategy MeasAct (Option Bool) Bool 1 :=
  .act .mZ (fun _ => .decide (fun r => r.getD false))

theorem compSys_resolves_single_bit_at_horizon_one (z x : Bool) :
    evalStrategy compSys measureFirstBit (z, x, none) = z := by
  cases z <;> rfl

/-! ## 8. Exact Finite Bell/CHSH Bound and 3-Cycle Cohomology (Self-Prompt 3) -/

abbrev Assign := Bool × Bool × Bool × Bool

def bSign (b : Bool) : Int :=
  if b then 1 else -1

def allAssigns : List Assign :=
  (Bool.false :: Bool.true :: []).flatMap fun a0 =>
  (Bool.false :: Bool.true :: []).flatMap fun a1 =>
  (Bool.false :: Bool.true :: []).flatMap fun b0 =>
  (Bool.false :: Bool.true :: []).map fun b1 =>
    (a0, a1, b0, b1)

def corrE00 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.1
def corrE01 (σ : Assign) : Int := bSign σ.1 * bSign σ.2.2.2
def corrE10 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.1
def corrE11 (σ : Assign) : Int := bSign σ.2.1 * bSign σ.2.2.2

def chshTerm (σ : Assign) : Int :=
  corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ

/-- Every deterministic 4-tuple takes CHSH value strictly `+2` or `-2`. -/
theorem chshTerm_pm_two (σ : Assign) : chshTerm σ = 2 ∨ chshTerm σ = -2 := by
  rcases σ with ⟨a0, a1, b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

def sumWeights (w : Assign → Nat) : List Assign → Nat
  | [] => 0
  | σ :: l => w σ + sumWeights w l

def sumWeighted (w : Assign → Nat) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => (w σ : Int) * f σ + sumWeighted w f l

private theorem neg_two_mul_nat_le_two_mul_nat :
    ∀ n : Nat, (-2 : Int) * (n : Int) ≤ 2 * (n : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := neg_two_mul_nat_le_two_mul_nat k
    have hL : (-2 : Int) * ((k + 1 : Nat) : Int) = (-2 : Int) * (k : Int) + (-2) := by omega
    have hR : (2 : Int) * ((k + 1 : Nat) : Int) = (2 : Int) * (k : Int) + 2 := by omega
    rw [hL, hR]
    exact Int.add_le_add ih (by decide)

/-- Exact finite integer CHSH inequality: for arbitrary nonnegative integer weights `w`,
    the weighted CHSH sum stays inside `[-2·W, +2·W]`. -/
theorem finite_chsh_bound (w : Assign → Nat) :
    ∀ l : List Assign,
      -2 * (sumWeights w l : Int) ≤ sumWeighted w chshTerm l ∧
      sumWeighted w chshTerm l ≤ 2 * (sumWeights w l : Int)
  | [] => by simp [sumWeights, sumWeighted]
  | σ :: l => by
    have ih := finite_chsh_bound w l
    have hL : (-2 : Int) * (sumWeights w (σ :: l) : Int) =
        (-2 : Int) * (w σ : Int) + (-2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hR : (2 : Int) * (sumWeights w (σ :: l) : Int) =
        (2 : Int) * (w σ : Int) + (2 : Int) * (sumWeights w l : Int) := by
      simp only [sumWeights]
      omega
    have hBase := neg_two_mul_nat_le_two_mul_nat (w σ)
    rcases chshTerm_pm_two σ with hPos | hNeg
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hPos]
        rw [hL, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add hBase ih.1
      · simp only [sumWeighted, hPos]
        rw [hR, Int.mul_comm (w σ : Int) 2]
        exact Int.add_le_add (Int.le_refl _) ih.2
    · refine ⟨?_, ?_⟩
      · simp only [sumWeighted, hNeg]
        rw [hL, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add (Int.le_refl _) ih.1
      · simp only [sumWeighted, hNeg]
        rw [hR, Int.mul_comm (w σ : Int) (-2)]
        exact Int.add_le_add hBase ih.2

theorem sumWeighted_chshTerm_decomp (w : Assign → Nat) :
    ∀ l : List Assign,
      sumWeighted w chshTerm l =
        sumWeighted w corrE00 l + sumWeighted w corrE01 l +
        sumWeighted w corrE10 l - sumWeighted w corrE11 l
  | [] => by simp [sumWeighted]
  | σ :: l => by
    have ih := sumWeighted_chshTerm_decomp w l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : (w σ : Int) * chshTerm σ =
        (w σ : Int) * corrE00 σ + (w σ : Int) * corrE01 σ +
        (w σ : Int) * corrE10 σ - (w σ : Int) * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumWeighted, hMul, ih]
    omega

/-- Any nonnegative global weight table realizing the PR-box correlators `(M, M, M, -M)`
    with positive total weight `0 < M` is blocked inside classical linear bounds (`4M ≤ 2M`). -/
theorem pr_box_no_global_distribution (w : Assign → Nat)
    (hPos : 0 < sumWeights w allAssigns) :
    let M : Int := (sumWeights w allAssigns : Int)
    ¬ (sumWeighted w corrE00 allAssigns = M ∧
       sumWeighted w corrE01 allAssigns = M ∧
       sumWeighted w corrE10 allAssigns = M ∧
       sumWeighted w corrE11 allAssigns = -M) := by
  intro M ⟨h00, h01, h10, h11⟩
  have hBound := (finite_chsh_bound w allAssigns).2
  have hDecomp := sumWeighted_chshTerm_decomp w allAssigns
  have hEq4 : sumWeighted w chshTerm allAssigns = ((4 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  have hEq2 : (2 : Int) * (sumWeights w allAssigns : Int) = ((2 * sumWeights w allAssigns : Nat) : Int) := by
    omega
  rw [hEq4, hEq2] at hBound
  have hNat : 4 * sumWeights w allAssigns ≤ 2 * sumWeights w allAssigns := Int.ofNat_le.mp hBound
  omega

/-- Each individual PR-box context pair `(1, 1, 1, -1)` is locally realizable (`K = 1` per fiber). -/
theorem pr_box_locally_consistent :
    (∃ σ : Assign, corrE00 σ = 1) ∧
    (∃ σ : Assign, corrE01 σ = 1) ∧
    (∃ σ : Assign, corrE10 σ = 1) ∧
    (∃ σ : Assign, corrE11 σ = -1) := by
  refine ⟨⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, true), by decide⟩,
          ⟨(true, true, true, false), by decide⟩⟩

def intPosPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNegPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem int_pos_sub_neg (z : Int) :
    z = (intPosPart z : Int) - (intNegPart z : Int) := by
  cases z with
  | ofNat n => simp [intPosPart, intNegPart]
  | negSucc n =>
    simp [intPosPart, intNegPart]
    omega

def sumInt (v : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ + sumInt v l

def sumSignedWeighted (v : Assign → Int) (f : Assign → Int) : List Assign → Int
  | [] => 0
  | σ :: l => v σ * f σ + sumSignedWeighted v f l

theorem sumInt_eq_pos_sub_neg (v : Assign → Int) :
    ∀ l : List Assign,
      sumInt v l =
        (sumWeights (fun σ => intPosPart (v σ)) l : Int) -
        (sumWeights (fun σ => intNegPart (v σ)) l : Int)
  | [] => by simp [sumInt, sumWeights]
  | σ :: l => by
    have ih := sumInt_eq_pos_sub_neg v l
    have hz := int_pos_sub_neg (v σ)
    simp only [sumInt, sumWeights]
    omega

theorem sumSignedWeighted_eq_pos_sub_neg (v f : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v f l =
        sumWeighted (fun σ => intPosPart (v σ)) f l -
        sumWeighted (fun σ => intNegPart (v σ)) f l
  | [] => by simp [sumSignedWeighted, sumWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_eq_pos_sub_neg v f l
    have hz := int_pos_sub_neg (v σ)
    have hMul : v σ * f σ =
        ((intPosPart (v σ) : Int) * f σ) - ((intNegPart (v σ) : Int) * f σ) :=
      (congrArg (· * f σ) hz).trans (Int.sub_mul _ _ _)
    simp only [sumSignedWeighted, sumWeighted, hMul, ih]
    omega

theorem sumSignedWeighted_chshTerm_decomp (v : Assign → Int) :
    ∀ l : List Assign,
      sumSignedWeighted v chshTerm l =
        sumSignedWeighted v corrE00 l + sumSignedWeighted v corrE01 l +
        sumSignedWeighted v corrE10 l - sumSignedWeighted v corrE11 l
  | [] => by simp [sumSignedWeighted]
  | σ :: l => by
    have ih := sumSignedWeighted_chshTerm_decomp v l
    have hTerm : chshTerm σ = corrE00 σ + corrE01 σ + corrE10 σ - corrE11 σ := rfl
    have hMul : v σ * chshTerm σ =
        v σ * corrE00 σ + v σ * corrE01 σ +
        v σ * corrE10 σ - v σ * corrE11 σ := by
      rw [hTerm, Int.mul_sub, Int.mul_add, Int.mul_add]
    simp only [sumSignedWeighted, hMul, ih]
    omega

/-- Codex Prompt 10 (Exact Signed Bell Negative-Mass Lower Bound): for any integer-weighted
    affine combination `v` with total signed sum `W` realizing the PR-box correlators `(W, W, W, -W)`,
    the negative mass `N` satisfies `W ≤ 2 * N` (`N / W ≥ 1/2`). -/
theorem pr_box_signed_negative_mass_lower_bound (v : Assign → Int) (W : Nat)
    (hSum : sumInt v allAssigns = (W : Int))
    (h00 : sumSignedWeighted v corrE00 allAssigns = (W : Int))
    (h01 : sumSignedWeighted v corrE01 allAssigns = (W : Int))
    (h10 : sumSignedWeighted v corrE10 allAssigns = (W : Int))
    (h11 : sumSignedWeighted v corrE11 allAssigns = -(W : Int)) :
    W ≤ 2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns := by
  have hBoundPos : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) :=
    (finite_chsh_bound (fun σ => intPosPart (v σ)) allAssigns).2
  have hBoundNeg : -2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int) ≤
      sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns :=
    (finite_chsh_bound (fun σ => intNegPart (v σ)) allAssigns).1
  have hNegFlip : -sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns ≤
      -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.neg_le_neg hBoundNeg
  have hLeRaw : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) ≤
      2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) :=
    Int.add_le_add hBoundPos hNegFlip
  have hDecomp := sumSignedWeighted_chshTerm_decomp v allAssigns
  rw [h00, h01, h10, h11] at hDecomp
  have hSplit := sumSignedWeighted_eq_pos_sub_neg v chshTerm allAssigns
  have hLhsEq : sumWeighted (fun σ => intPosPart (v σ)) chshTerm allAssigns +
        (-sumWeighted (fun σ => intNegPart (v σ)) chshTerm allAssigns) =
      ((4 * W : Nat) : Int) := by
    omega
  have hRhsEq : 2 * (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) +
        -(-2 * (sumWeights (fun σ => intNegPart (v σ)) allAssigns : Int)) =
      ((2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
        2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  rw [hLhsEq, hRhsEq] at hLeRaw
  have hNatLe : 4 * W ≤
      2 * sumWeights (fun σ => intPosPart (v σ)) allAssigns +
      2 * sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat_le.mp hLeRaw
  have hSumSplit := sumInt_eq_pos_sub_neg v allAssigns
  have hBNInt : (sumWeights (fun σ => intPosPart (v σ)) allAssigns : Int) =
      ((W + sumWeights (fun σ => intNegPart (v σ)) allAssigns : Nat) : Int) := by
    omega
  have hBN : sumWeights (fun σ => intPosPart (v σ)) allAssigns =
      W + sumWeights (fun σ => intNegPart (v σ)) allAssigns :=
    Int.ofNat.inj hBNInt
  omega

/-- Codex Prompt 10 tightness witness: `v σ = 1 + chshTerm σ` gives `8` weights `+3` and
    `8` weights `-1`, with total weight `16`, negative mass `8 = 16 / 2`, and exact PR-box correlators. -/
def codexSignedPR (σ : Assign) : Int :=
  1 + chshTerm σ

theorem pr_box_signed_negative_mass_tight :
    sumInt codexSignedPR allAssigns = 16 ∧
    sumWeights (fun σ => intNegPart (codexSignedPR σ)) allAssigns = 8 ∧
    sumSignedWeighted codexSignedPR corrE00 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE01 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE10 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE11 allAssigns = -16 := by
  decide

/-- Edge coboundary map `δ f` around a 3-cycle `Fin 3 → Bool`. -/
def cycle3Delta (f : Fin 3 → Bool) : Bool × Bool × Bool :=
  (Bool.xor (f 0) (f 1), Bool.xor (f 1) (f 2), Bool.xor (f 2) (f 0))

theorem cycle3_coboundary_even (f : Fin 3 → Bool) :
    let d := cycle3Delta f
    Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
  simp [cycle3Delta, hf0, hf1, hf2]

/-- `H¹(C₃; ℤ/2) ≠ 0`: `(true, true, true)` is not a coboundary of any vertex assignment `Fin 3 → Bool`. -/
theorem cycle3_all_true_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, true, true) := by
  rintro ⟨f, hf⟩
  have hEven := cycle3_coboundary_even f
  rw [hf] at hEven
  exact Bool.noConfusion hEven

/-- `H¹(path) = 0`: every edge-difference pair `(d₁, d₂)` on the 3-vertex path
    integrates constructively to a vertex 0-cochain `f : Fin 3 → Bool`. -/
theorem path_every_1cochain_is_coboundary (d : Bool × Bool) :
    ∃ f : Fin 3 → Bool, pathDiff f = d := by
  rcases d with ⟨d1, d2⟩
  refine ⟨fun i => match i.val with | 0 => false | 1 => d1 | _ => Bool.xor d1 d2, ?_⟩
  cases d1 <;> cases d2 <;> rfl

/-- Complete `H¹(C₃; ℤ/2)` characterization: a 1-cochain `d : Bool × Bool × Bool`
    lies in the image of `cycle3Delta` iff its XOR sum around the 3-cycle vanishes. -/
theorem cycle3_coboundary_iff_even (d : Bool × Bool × Bool) :
    (∃ f : Fin 3 → Bool, cycle3Delta f = d) ↔
      Bool.xor (Bool.xor d.1 d.2.1) d.2.2 = false := by
  constructor
  · rintro ⟨f, rfl⟩
    exact cycle3_coboundary_even f
  · rcases d with ⟨d0, d1, d2⟩
    intro hEven
    refine ⟨fun i => match i.val with | 0 => false | 1 => d0 | _ => Bool.xor d0 d1, ?_⟩
    cases d0 <;> cases d1 <;> cases d2 <;>
    first
    | rfl
    | (exfalso; exact Bool.noConfusion hEven)

/-- Corollary (FUGU Prompt 3 single-edge defect): `(true, false, false)` is not a coboundary on `C₃`. -/
theorem cycle3_single_defect_not_coboundary :
    ¬ ∃ f : Fin 3 → Bool, cycle3Delta f = (true, false, false) := by
  intro hEx
  have hFalse := (cycle3_coboundary_iff_even (true, false, false)).mp hEx
  exact Bool.noConfusion hFalse

/-! ## 9. Unified Epistemic Outcome and Physics / Agentic AI Toy Instances (Self-Prompt 4) -/

/-- Either a constructive depth-`horizon` adaptive strategy resolving `need` on all states `X`,
    or an explicit no-go certificate ruling out every strategy at that horizon. -/
inductive EpistemicOutcome {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    (sys : DynamicSystem X A P) (horizon : Nat) (need : X → Y) : Type (max u v w r) where
  | resolved
      (strat : AdaptiveStrategy A P Y horizon)
      (sound : ∀ x : X, evalStrategy sys strat x = need x)
  | obstructed
      (x y : X)
      (sameTree : SameReportTree sys (horizon + 1) x y)
      (diffNeed : need x ≠ need y)
  | obstructedDirect
      (noStrat : ¬ ∃ strat : AdaptiveStrategy A P Y horizon, ∀ x : X, evalStrategy sys strat x = need x)

/-- Mutual-exclusivity soundness: an `obstructed` witness inside `EpistemicOutcome`
    rules out any `resolved` adaptive strategy at that horizon. -/
theorem epistemic_obstructed_rules_out_resolved
    {X : Type u} {A : Type v} {P : Type w} {Y : Type r}
    {sys : DynamicSystem X A P} {horizon : Nat} {need : X → Y}
    (x y : X) (hTree : SameReportTree sys (horizon + 1) x y) (hNeed : need x ≠ need y) :
    ¬ ∃ strat : AdaptiveStrategy A P Y horizon, ∀ s : X, evalStrategy sys strat s = need s := by
  rintro ⟨strat, hSound⟩
  apply hNeed
  rw [← hSound x, ← hSound y]
  exact sameReportTree_blinds_strategy sys strat hTree

/-- Physics Toy (1a): one prepared copy `(z, x)` under `compSys` yields an `obstructedDirect`
    outcome at every horizon `t` when asked to recover both complementary bits. -/
def physicsOneCopyObstructed (t : Nat) :
    EpistemicOutcome compSys t (fun s => (s.1, s.2.1)) :=
  EpistemicOutcome.obstructedDirect (fun ⟨strat, hSound⟩ =>
    no_adaptive_strategy_recovers_both_complementary_bits t strat (fun z x => hSound (z, x, none)))

/-- Physics Toy (1b): recovering one observable (`z`) succeeds constructively at horizon `1`. -/
def physicsSingleObservableResolved :
    EpistemicOutcome compSys 1 (fun s => s.1) :=
  EpistemicOutcome.resolved measureFirstBit (fun ⟨z, _, _⟩ => by
    cases z <;> rfl)

/-- Agentic AI Toy (2a): 3 target labels (`Fin 3`) with 1-bit memory (`Fin 2`) at horizon `0`
    always yields a witnessed `obstructed` outcome via `fin_pigeonhole`. -/
def agenticSmallMemObstructed (rep : Fin 3 → Fin 2) :
    let sys : DynamicSystem (Fin 3) Unit (Fin 2) := { rep := rep, step := fun x _ => x }
    EpistemicOutcome sys 0 id :=
  let sys : DynamicSystem (Fin 3) Unit (Fin 2) := { rep := rep, step := fun x _ => x }
  let pair := fin_pigeonhole rep
  EpistemicOutcome.obstructedDirect (by
    rintro ⟨strat, hSound⟩
    cases strat with
    | decide ans =>
      rcases pair with ⟨i, j, hNe, hEq⟩
      apply hNe
      have hi := hSound i
      have hj := hSound j
      simp only [evalStrategy, id] at hi hj
      rw [← hi, ← hj, hEq])

/-- Agentic AI Toy (2b): 2-bit memory (`Fin 4`) resolves 3 target labels at horizon `0`. -/
def agenticAdequateMemResolved :
    let sys : DynamicSystem (Fin 3) Unit (Fin 4) :=
      { rep := fun x => ⟨x.val, by omega⟩, step := fun x _ => x }
    EpistemicOutcome sys 0 id :=
  let sys : DynamicSystem (Fin 3) Unit (Fin 4) :=
    { rep := fun x => ⟨x.val, by omega⟩, step := fun x _ => x }
  EpistemicOutcome.resolved
    (.decide fun p => ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩)
    (fun x => by
      rcases x with ⟨k, hk⟩
      match k with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega)

/-- Agentic AI Toy (2c): on `horizonSys T`, horizon `T` yields an explicit `obstructed` outcome,
    while restricted initial states at horizon `T + 1` separate cleanly via `strict_horizon_separation`. -/
def agenticHorizonObstructed (T : Nat) :
    EpistemicOutcome (horizonSys T) T (fun s => s.1) :=
  EpistemicOutcome.obstructed (false, 0) (true, 0)
    (horizonSys_sameReportTree T (T + 1) 0 (by omega))
    (by decide)

def agenticHorizonResolvedOnStart (T : Nat) :
    EpistemicOutcome (DynamicSystem.mk (fun s : Bool × Nat => (horizonSys T).rep s) (fun s a => (horizonSys T).step s a))
      (T + 1) (fun s => s.1) :=
  EpistemicOutcome.resolved (runUnitsAndRead (T + 1)) (fun ⟨b, k⟩ => by
    have hEval := runUnitsAndRead_eval T (T + 1) b k
    have hGe : T + 1 ≤ k + (T + 1) := by omega
    simpa [horizonSys, hGe] using hEval)

/-- Dynamic coalition system exposing the joint product report tuple across all observers `i : Fin n`. -/
def coalitionSys {X : Type u} {A : Type v} {n : Nat} {P : Fin n → Type w}
    (step : X → A → X) (F : ObserverFamily X n P) :
    DynamicSystem X A ((i : Fin n) → P i) where
  rep := JointRep F
  step := step

theorem coalition_sameReportTree_of_each_observer {X : Type u} {A : Type v} {n : Nat}
    {P : Fin n → Type w} (step : X → A → X) (F : ObserverFamily X n P) :
    ∀ (t : Nat) {x y : X},
      (∀ i : Fin n, SameReportTree (DynamicSystem.mk (F.rep i) step) t x y) →
      SameReportTree (coalitionSys step F) t x y
  | 0, _, _, _ => trivial
  | t + 1, x, y, hEach => by
    refine ⟨funext (fun i => (hEach i).1), ?_⟩
    intro a
    exact coalition_sameReportTree_of_each_observer step F t (fun i => (hEach i).2 a)

/-- Unified multi-observer horizon no-go theorem: when every observer `i : Fin n`
    sees identical depth-`(horizon + 1)` report trees at `x` and `y` with `need x ≠ need y`,
    no depth-`horizon` adaptive coalition strategy resolves `need`. -/
theorem coalition_obstructed_if_each_observer_blind {X : Type u} {A : Type v} {n : Nat}
    {P : Fin n → Type w} {Y : Type r}
    (step : X → A → X) (F : ObserverFamily X n P) (horizon : Nat) (need : X → Y)
    {x y : X}
    (hBlind : ∀ i : Fin n, SameReportTree (DynamicSystem.mk (F.rep i) step) (horizon + 1) x y)
    (hNeed : need x ≠ need y) :
    ¬ ∃ strat : AdaptiveStrategy A ((i : Fin n) → P i) Y horizon,
        ∀ s : X, evalStrategy (coalitionSys step F) strat s = need s :=
  epistemic_obstructed_rules_out_resolved x y
    (coalition_sameReportTree_of_each_observer step F (horizon + 1) hBlind) hNeed

/-- Direct refutation of FUGU Prompt 4's single-observer `obstructed` branch:
    every observer `i` in `jointFam` sees an individual `Obstruction`, yet the
    horizon-0 coalition strategy resolves `obsNeed` cleanly. -/
theorem single_observer_obstructed_does_not_block_coalition_resolved :
    (∀ i : Fin 2, ∃ _ : Obstruction (ReportTask.mk (jointFam.rep i) obsNeed), True) ∧
    ∃ strat : AdaptiveStrategy Unit ((i : Fin 2) → Bool) Bool 0,
      ∀ x : Fin 3, evalStrategy (coalitionSys (fun s _ => s) jointFam) strat x = obsNeed x := by
  refine ⟨joint_adequate_while_each_observer_obstructed.1, ?_⟩
  refine ⟨.decide (fun r => Bool.and (Bool.not (r 0)) (r 1)), ?_⟩
  intro x
  rcases x with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

/-- Agentic AI Toy (FUGU Model 2, wired into `EpistemicOutcome`): state `(fnameOk, contentOk)`
    where observing the first bit makes filename claims self-checkable (`resolved`),
    hidden content requires an external witness lift (`obstructed`), and adjoining the
    second observer channel resolves content at horizon `0`. -/
def agentWorldSys : DynamicSystem (Bool × Bool) Unit Bool where
  rep := Prod.fst
  step := fun s _ => s

def agentFilenameSelfCheckable :
    EpistemicOutcome agentWorldSys 0 Prod.fst :=
  EpistemicOutcome.resolved (.decide id) (fun _ => rfl)

def agentContentNeedsExternalLift :
    EpistemicOutcome agentWorldSys 0 Prod.snd :=
  EpistemicOutcome.obstructed (false, false) (false, true)
    ⟨rfl, fun _ => trivial⟩
    (by decide)

def agentWithExternalWitness : ObserverFamily (Bool × Bool) 2 (fun _ => Bool) where
  rep := fun i s => match i.val with | 0 => s.1 | _ => s.2

def agentContentResolvedAfterExternalLift :
    EpistemicOutcome (coalitionSys (fun s (_ : Unit) => s) agentWithExternalWitness) 0 Prod.snd :=
  EpistemicOutcome.resolved (.decide (fun r => r 1)) (fun _ => rfl)

/-! ## 10. Faithful Common Carriers and Cover-Refinement Invariance (`v0.9`, Codex Round 2 + DeepSeek) -/

namespace Carrier

abbrev Arrow (P Q : Type) := P → Option Q

structure BundleTerms (X : Type) (n : Nat) where
  P : Fin n → Type
  R : Fin n → Type
  D : (i : Fin n) → P i → P i → R i
  Z : (i : Fin n) → R i → Prop
  rep : (i : Fin n) → X → P i
  trans : (i j : Fin n) → Arrow (P i) (P j)

def Same {X : Type} {n : Nat} (T : BundleTerms X n) (i : Fin n) (p q : T.P i) : Prop :=
  T.Z i (T.D i p q)

def Coherent {X : Type} {n : Nat} (T : BundleTerms X n) (i j : Fin n) : Prop :=
  (∀ p q, T.trans i j p = some q ↔ T.trans j i q = some p) ∧
  (∀ p p' q q', T.trans i j p = some q → T.trans i j p' = some q' →
    (Same T i p p' ↔ Same T j q q'))

/-- Observer-free common vocabulary reflecting local sameness within every observer
    and respecting every declared partial translation across observers. -/
structure FaithfulCarrier {X : Type} {n : Nat} (T : BundleTerms X n) where
  Carrier : Type
  name : (i : Fin n) → T.P i → Carrier
  reflects : ∀ i p q, name i p = name i q ↔ Same T i p q
  respects : ∀ i j p q, T.trans i j p = some q → name i p = name j q

abbrev Token {X : Type} {n : Nat} (T : BundleTerms X n) := Sigma T.P

inductive TokenPath {X : Type} {n : Nat} (T : BundleTerms X n) :
    Token T → Token T → Prop where
  | id (p) : TokenPath T p p
  | within (i p q) : Same T i p q → TokenPath T ⟨i, p⟩ ⟨i, q⟩
  | across (i j p q) : T.trans i j p = some q → TokenPath T ⟨i, p⟩ ⟨j, q⟩
  | rev {a b} : TokenPath T a b → TokenPath T b a
  | join {a b c} : TokenPath T a b → TokenPath T b c → TokenPath T a c

def NoDrift {X : Type} {n : Nat} (T : BundleTerms X n) : Prop :=
  ∀ i p q, TokenPath T ⟨i, p⟩ ⟨i, q⟩ → Same T i p q

theorem tokenPath_names {X : Type} {n : Nat} {T : BundleTerms X n}
    (C : FaithfulCarrier T) {a b : Token T}
    (h : TokenPath T a b) : C.name a.1 a.2 = C.name b.1 b.2 := by
  induction h with
  | id => rfl
  | within i p q e => exact (C.reflects i p q).mpr e
  | across i j p q e => exact C.respects i j p q e
  | rev _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def pathSetoid {X : Type} {n : Nat} (T : BundleTerms X n) : Setoid (Token T) :=
  ⟨TokenPath T, ⟨TokenPath.id, TokenPath.rev, TokenPath.join⟩⟩

def gluedCarrier {X : Type} {n : Nat} (T : BundleTerms X n) (h : NoDrift T) :
    FaithfulCarrier T where
  Carrier := Quotient (pathSetoid T)
  name := fun i p => Quotient.mk _ ⟨i, p⟩
  reflects := fun i p q =>
    ⟨fun eq => h i p q (Quotient.exact eq), fun s => Quotient.sound (TokenPath.within i p q s)⟩
  respects := fun i j p q e => Quotient.sound (TokenPath.across i j p q e)

/-- Existence of a faithful common carrier is equivalent to zero drift across all
    returning translation paths (choice-free via `Quotient`). -/
theorem faithful_iff_noDrift {X : Type} {n : Nat} (T : BundleTerms X n) :
    Nonempty (FaithfulCarrier T) ↔ NoDrift T :=
  ⟨fun ⟨C⟩ i p q e => (C.reflects i p q).mp (tokenPath_names C e),
   fun h => ⟨gluedCarrier T h⟩⟩

/-- When all three translations around a 3-observer triangle track the reports of the
    same case `x`, the round-trip closes with zero drift on that case. -/
theorem tracking_closes {X : Type} (T : BundleTerms X 3) (x : X)
    (h12 : T.trans 0 1 (T.rep 0 x) = some (T.rep 1 x))
    (h23 : T.trans 1 2 (T.rep 1 x) = some (T.rep 2 x))
    (h31 : T.trans 2 0 (T.rep 2 x) = some (T.rep 0 x)) :
    Option.bind (Option.bind (T.trans 0 1 (T.rep 0 x)) (T.trans 1 2)) (T.trans 2 0) =
      some (T.rep 0 x) := by
  rw [h12]
  change Option.bind (T.trans 1 2 (T.rep 1 x)) (T.trans 2 0) = some (T.rep 0 x)
  rw [h23]
  exact h31

/-- A sub-bundle embedding preserving report spaces, translations, and local sameness:
    models adding new observers (`Fin m` refining `Fin n`) without altering existing semantics. -/
structure SubBundle {X : Type} {n m : Nat}
    (T : BundleTerms X n) (T' : BundleTerms X m) where
  idx : Fin n → Fin m
  mapP : (i : Fin n) → T.P i → T'.P (idx i)
  preservesTrans : ∀ i j p q, T.trans i j p = some q →
    T'.trans (idx i) (idx j) (mapP i p) = some (mapP j q)
  preservesSame : ∀ i p q, Same T i p q → Same T' (idx i) (mapP i p) (mapP i q)
  reflectsSame : ∀ i p q, Same T' (idx i) (mapP i p) (mapP i q) → Same T i p q

theorem subBundle_lifts_path {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T') :
    ∀ {a b : Token T}, TokenPath T a b →
      TokenPath T' ⟨E.idx a.1, E.mapP a.1 a.2⟩ ⟨E.idx b.1, E.mapP b.1 b.2⟩
  | _, _, .id _ => TokenPath.id _
  | _, _, .within i p q hS => TokenPath.within _ _ _ (E.preservesSame i p q hS)
  | _, _, .across i j p q hT => TokenPath.across _ _ _ _ (E.preservesTrans i j p q hT)
  | _, _, .rev h => TokenPath.rev (subBundle_lifts_path E h)
  | _, _, .join h₁ h₂ => TokenPath.join (subBundle_lifts_path E h₁) (subBundle_lifts_path E h₂)

/-- Cover-refinement invariance: extending a bundle with any number of additional
    observers preserving `T`'s translations and local `Same` semantics preserves drift
    and cannot produce a `FaithfulCarrier`. -/
theorem cover_refinement_preserves_drift {X : Type} {n m : Nat}
    {T : BundleTerms X n} {T' : BundleTerms X m} (E : SubBundle T T')
    (hDrift : ¬ NoDrift T) : ¬ Nonempty (FaithfulCarrier T') := by
  intro ⟨C'⟩
  apply hDrift
  intro i p q hPath
  have hPath' := subBundle_lifts_path E hPath
  have hSame' := ((faithful_iff_noDrift T').mp ⟨C'⟩) (E.idx i) (E.mapP i p) (E.mapP i q) hPath'
  exact E.reflectsSame i p q hSame'

def literalBundle {X : Type} (n : Nat) (V : Fin n → Type)
    (q : (i : Fin n) → X → V i) (r : (i j : Fin n) → Arrow (V i) (V j)) :
    BundleTerms X n where
  P := V
  R := fun i => V i × V i
  D := fun _ a b => (a, b)
  Z := fun _ p => p.1 = p.2
  rep := q
  trans := r

def twistTrans (i j : Fin 3) (b : Bool) : Option Bool :=
  match i.val, j.val with
  | 0, 1 => some b
  | 1, 0 => some b
  | 1, 2 => some b
  | 2, 1 => some b
  | 2, 0 => some (!b)
  | 0, 2 => some (!b)
  | _, _ => if i = j then some b else none

def twistedBundle : BundleTerms Bool 3 :=
  literalBundle 3 (fun _ => Bool) (fun _ b => b) twistTrans

theorem twisted_no_faithful_carrier : ¬ Nonempty (FaithfulCarrier twistedBundle) := by
  intro hNon
  have hNo := (faithful_iff_noDrift twistedBundle).mp hNon
  have h01 : TokenPath twistedBundle ⟨0, false⟩ ⟨1, false⟩ :=
    @TokenPath.across _ _ twistedBundle 0 1 false false rfl
  have h12 : TokenPath twistedBundle ⟨1, false⟩ ⟨2, false⟩ :=
    @TokenPath.across _ _ twistedBundle 1 2 false false rfl
  have h20 : TokenPath twistedBundle ⟨2, false⟩ ⟨0, true⟩ :=
    @TokenPath.across _ _ twistedBundle 2 0 false true rfl
  have hLoop : TokenPath twistedBundle ⟨0, false⟩ ⟨0, true⟩ :=
    TokenPath.join h01 (TokenPath.join h12 h20)
  have hSame := hNo 0 false true hLoop
  exact Bool.noConfusion hSame

theorem twisted_refinement_no_faithful_carrier {m : Nat}
    {T' : BundleTerms Bool m} (E : SubBundle twistedBundle T') :
    ¬ Nonempty (FaithfulCarrier T') :=
  cover_refinement_preserves_drift E (fun h =>
    twisted_no_faithful_carrier ((faithful_iff_noDrift twistedBundle).mpr h))

end Carrier

/-! ## 11. Operational Limits Receipt, Policy-Dependent Disturbance, and Agent Boundary (`v0.9`, Codex Round 2) -/

namespace Operational

open Carrier

structure ReplySystem (X A O : Type) where
  step : X → A → X
  reply : X → A → O

inductive ReplyTree (A O Y : Type) : Nat → Type where
  | done {d : Nat} (out : Y) : ReplyTree A O Y d
  | ask {d : Nat} (a : A) (next : O → ReplyTree A O Y d) : ReplyTree A O Y (d + 1)

def evalTree {X A O Y : Type} (S : ReplySystem X A O) :
    {t : Nat} → ReplyTree A O Y t → X → Y
  | _, .done y, _ => y
  | _, .ask a k, x => evalTree S (k (S.reply x a)) (S.step x a)

abbrev BitPair := Bool × Bool

def bitAt (x : BitPair) (a : Bool) : Bool := if a then x.2 else x.1
def pairXor (x : BitPair) : Bool := Bool.xor x.1 x.2

/-- One-copy destructive measurement: reading one bit returns its pre-action value
    and resets the complementary bit to `false`. -/
def disturbSys : ReplySystem BitPair Bool Bool where
  reply := bitAt
  step := fun x a => if a then (false, x.2) else (x.1, false)

def altPair (a : Bool) : BitPair := if a then (true, false) else (false, true)
def zeroPair : BitPair := (false, false)

theorem disturb_erases (a : Bool) :
    disturbSys.reply zeroPair a = disturbSys.reply (altPair a) a ∧
    disturbSys.step zeroPair a = disturbSys.step (altPair a) a ∧
    bitAt zeroPair (!a) ≠ bitAt (altPair a) (!a) := by
  cases a <;> decide

/-- Every distinct pair of `BitPair` inputs is separated by some 1-action experiment. -/
theorem disturb_pairwise_detectable (x y : BitPair) (hne : x ≠ y) :
    ∃ a : Bool, disturbSys.reply x a ≠ disturbSys.reply y a := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  all_goals first
    | exact absurd rfl hne
    | exact ⟨false, by decide⟩
    | exact ⟨true, by decide⟩

def lostInput {Y : Type} {d : Nat} : ReplyTree Bool Bool Y d → BitPair
  | .done _ => (false, true)
  | .ask a _ => altPair a

/-- Policy-dependent collision: which pair defeats a strategy depends on its first measurement. -/
theorem disturb_strategy_collision {Y : Type} {d : Nat} (s : ReplyTree Bool Bool Y d) :
    evalTree disturbSys s zeroPair = evalTree disturbSys s (lostInput s) ∧
    pairXor zeroPair ≠ pairXor (lostInput s) := by
  cases s with
  | done _ =>
    refine ⟨rfl, ?_⟩
    change pairXor zeroPair ≠ pairXor (false, true)
    decide
  | ask a f =>
    obtain ⟨hRep, hStep, _⟩ := disturb_erases a
    refine ⟨?_, ?_⟩
    · simp only [evalTree, lostInput, hRep, hStep]
    · change pairXor zeroPair ≠ pairXor (altPair a)
      cases a <;> decide

theorem disturb_no_xor_recovery {d : Nat} (s : ReplyTree Bool Bool Bool d) :
    ¬ (∀ x : BitPair, evalTree disturbSys s x = pairXor x) := by
  intro hGood
  obtain ⟨hEq, hSep⟩ := disturb_strategy_collision s
  apply hSep
  rw [← hGood zeroPair, ← hGood (lostInput s)]
  exact hEq

/-- Computable search result over a complete finite roster. -/
inductive Search (X : Type) (P : X → Prop) where
  | hit (x : X) (ok : P x)
  | miss (no : ∀ x, ¬ P x)

structure Roster (X : Type) where
  elems : List X
  complete : ∀ x : X, x ∈ elems

def listFind {X : Type} {P : X → Prop} [DecidablePred P] :
    (l : List X) → Search X (fun x => x ∈ l ∧ P x)
  | [] => .miss (fun _ ⟨hIn, _⟩ => by cases hIn)
  | x :: xs =>
    if hx : P x then .hit x ⟨List.Mem.head _, hx⟩
    else match listFind xs with
      | .hit y ⟨hIn, hy⟩ => .hit y ⟨List.Mem.tail _ hIn, hy⟩
      | .miss hNo => .miss (fun z ⟨hIn, hz⟩ => by
          cases hIn with
          | head => exact hx hz
          | tail _ hTail => exact hNo z ⟨hTail, hz⟩)

def Roster.find {X : Type} (xs : Roster X) (P : X → Prop) [DecidablePred P] : Search X P :=
  match listFind xs.elems with
  | .hit x ⟨_, h⟩ => .hit x h
  | .miss hNo => .miss (fun x hx => hNo x ⟨xs.complete x, hx⟩)

def boolRoster : Roster Bool where
  elems := [false, true]
  complete := fun b => by cases b <;> simp

def pairRoster : Roster BitPair where
  elems := [(false, false), (false, true), (true, false), (true, true)]
  complete := fun ⟨a, b⟩ => by cases a <;> cases b <;> simp

def prodRoster {X Y : Type} (xs : Roster X) (ys : Roster Y) : Roster (X × Y) where
  elems := xs.elems.flatMap (fun x => ys.elems.map (fun y => (x, y)))
  complete := fun ⟨x, y⟩ => by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨x, xs.complete x, y, ys.complete y, rfl⟩

structure Arena (X : Type) (n : Nat) where
  terms : BundleTerms X n
  V : Fin n → Type
  see : (i : Fin n) → terms.P i → V i
  congruent : ∀ i p q, Same terms i p q → see i p = see i q
  Act : Fin n → Type
  Out : Fin n → Type
  sys : (i : Fin n) → ReplySystem X (Act i) (Out i)

structure Budget where
  Cap : Nat → Nat → Nat
  glyphs : Nat
  width : Nat

def Budget.slots (b : Budget) : Nat := b.Cap b.glyphs b.width

abbrev Move (A O : Type) (m : Nat) := Option (A × (O → Fin m))
abbrev Round (A O : Type) (m : Nat) := Fin m → Move A O m

inductive Schedule (A O : Type) (m : Nat) : Nat → Type where
  | nil : Schedule A O m 0
  | cons {t : Nat} (now : Round A O m) (later : Schedule A O m t) : Schedule A O m (t + 1)

structure Program (V A O Y : Type) (m t : Nat) where
  init : V → Fin m
  plan : Schedule A O m t
  read : Fin m → Y

def drive {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → Fin m
  | _, .nil, z, _ => z
  | _, .cons now later, z, x =>
    match now z with
    | none => drive S later z x
    | some (a, upd) => drive S later (upd (S.reply x a)) (S.step x a)

def padTree {A O Y : Type} : {d : Nat} → ReplyTree A O Y d → ReplyTree A O Y (d + 1)
  | _, .done y => .done y
  | _, .ask a k => .ask a (fun o => padTree (k o))

theorem padTree_runs {X A O Y : Type} (sys : ReplySystem X A O)
    {t : Nat} (s : ReplyTree A O Y t) (x : X) :
    evalTree sys (padTree s) x = evalTree sys s x := by
  induction s generalizing x with
  | done => rfl
  | ask a k ih => exact ih _ _

def unroll {A O Y : Type} {m : Nat} (read : Fin m → Y) :
    {t : Nat} → Schedule A O m t → Fin m → ReplyTree A O Y t
  | _, .nil, z => .done (read z)
  | _, .cons now later, z =>
    match now z with
    | none => padTree (unroll read later z)
    | some (a, upd) => .ask a (fun o => unroll read later (upd o))

theorem unroll_runs {X A O Y : Type} {m t : Nat} (read : Fin m → Y)
    (sys : ReplySystem X A O) (c : Schedule A O m t) (z : Fin m) (x : X) :
    evalTree sys (unroll read c z) x = read (drive sys c z x) := by
  induction c generalizing x z with
  | nil => rfl
  | cons now later ih =>
    cases e : now z with
    | none => simp only [drive, unroll, e, padTree_runs, ih]
    | some v =>
      rcases v with ⟨a, upd⟩
      simp only [drive, unroll, e, evalTree, ih]

def view {X : Type} {n : Nat} (a : Arena X n) (i : Fin n) (x : X) : a.V i :=
  a.see i (a.terms.rep i x)

abbrev Candidate {X : Type} {n : Nat} (a : Arena X n) (b : Budget) (t : Nat) (Y : Type) :=
  Sigma fun i : Fin n => Program (a.V i) (a.Act i) (a.Out i) Y b.slots t

def memory {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Fin b.slots :=
  drive (a.sys c.1) c.2.plan (c.2.init (view a c.1 x)) x

def exec {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Y :=
  c.2.read (memory c x)

def exactNeed {X Y : Type} (f : X → Y) (x : X) (y : Y) : Prop := y = f x

def Wins {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (need : X → Y → Prop) (c : Candidate a b t Y) : Prop :=
  ∀ x, need x (exec c x)

inductive EpistemicLimitReceipt {X : Type} {n : Nat}
    (a : Arena X n) (b : Budget) (t : Nat) {Y : Type} (need : X → Y → Prop) : Type where
  | solved (c : Candidate a b t Y) (sound : Wins need c)
  | blocked (refute : (c : Candidate a b t Y) → {x : X // ¬ need x (exec c x)})

def succeeds {X : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    {Y : Type} {need : X → Y → Prop} :
    EpistemicLimitReceipt a b t need → Bool
  | .solved .. => true
  | .blocked .. => false

theorem receipt_verdict_iff {X : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    {Y : Type} {need : X → Y → Prop} (r : EpistemicLimitReceipt a b t need) :
    succeeds r = true ↔ ∃ c : Candidate a b t Y, Wins need c := by
  cases r with
  | solved c ok => exact ⟨fun _ => ⟨c, ok⟩, fun _ => rfl⟩
  | blocked bad =>
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨c, ok⟩
      exact False.elim ((bad c).property (ok (bad c).val))

def reread {X Y U : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (c : Candidate a b t Y) (f : Fin b.slots → U) : Candidate a b t U :=
  ⟨c.1, ⟨c.2.init, c.2.plan, f⟩⟩

abbrev Policy {X : Type} {n : Nat} (a : Arena X n) (b : Budget) (t : Nat) :=
  Candidate a b t Unit

def Refines {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (p : Policy a b t) (f : X → Y) : Prop :=
  ∀ x y, memory p x = memory p y → f x = f y

def deriveReader {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (xs : Roster X) (other : Y) (p : Policy a b t) (f : X → Y) (m : Fin b.slots) : Y :=
  match xs.find (fun x => memory p x = m) with
  | .hit x _ => f x
  | .miss _ => other

theorem derived_correct {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (xs : Roster X) (other : Y) (p : Policy a b t) (f : X → Y) (h : Refines p f) :
    Wins (exactNeed f) (reread p (deriveReader xs other p f)) := by
  intro x
  change deriveReader xs other p f (memory p x) = f x
  unfold deriveReader
  cases xs.find (fun y => memory p y = memory p x) with
  | hit y eq => exact h y x eq
  | miss no => exact False.elim (no x rfl)

theorem uniform_policy_iff {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (xs : Roster X) (other : Y) (f : X → Y)
    (r : EpistemicLimitReceipt a b t (exactNeed f)) :
    succeeds r = true ↔ ∃ p : Policy a b t, Refines p f := by
  rw [receipt_verdict_iff]
  constructor
  · rintro ⟨c, ok⟩
    refine ⟨reread c (fun _ => ()), fun x y eq => ?_⟩
    exact (ok x).symm.trans ((congrArg c.2.read eq).trans (ok y))
  · rintro ⟨p, h⟩
    exact ⟨_, derived_correct xs other p f h⟩

def SwapPair {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (p : Policy a b t) (f : X → Y) (z : X × X) : Prop :=
  memory p z.1 = memory p z.2 ∧ f z.1 ≠ f z.2

instance {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    [DecidableEq Y] (p : Policy a b t) (f : X → Y) :
    DecidablePred (SwapPair p f) :=
  fun z => inferInstanceAs (Decidable (memory p z.1 = memory p z.2 ∧ f z.1 ≠ f z.2))

def policyCounterexample {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    [DecidableEq Y] (xs : Roster X) (other : Y) (f : X → Y)
    (r : EpistemicLimitReceipt a b t (exactNeed f)) (hBlocked : succeeds r = false)
    (p : Policy a b t) : {z : X × X // SwapPair p f z} :=
  match (prodRoster xs xs).find (SwapPair p f) with
  | .hit pair h => ⟨pair, h⟩
  | .miss no => False.elim (by
      have refines : Refines p f := fun x y same =>
        Decidable.byContradiction (fun sep => no (x, y) ⟨same, sep⟩)
      have yes := (uniform_policy_iff xs other f r).mpr ⟨p, refines⟩
      exact Bool.noConfusion (hBlocked.symm.trans yes))

/-- Exact operational limit criterion: recovery is blocked across a finite roster
    iff every policy collides in terminal memory on two differently answered cases. -/
theorem limit_iff {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    [DecidableEq Y] (xs : Roster X) (other : Y) (f : X → Y)
    (r : EpistemicLimitReceipt a b t (exactNeed f)) :
    succeeds r = false ↔
      ∀ p : Policy a b t, ∃ x y, memory p x = memory p y ∧ f x ≠ f y := by
  constructor
  · intro h p
    let w := policyCounterexample xs other f r h p
    exact ⟨w.val.1, w.val.2, w.property⟩
  · intro no
    cases e : succeeds r with
    | false => rfl
    | true =>
      obtain ⟨p, ok⟩ := (uniform_policy_iff xs other f r).mp e
      obtain ⟨x, y, same, apart⟩ := no p
      exact False.elim (apart (ok _ _ same))

def uniformArena {X V A O : Type} (n : Nat) (look : Fin n → X → V)
    (sys : Fin n → ReplySystem X A O) : Arena X n where
  terms := literalBundle n (fun _ => V) look (fun i j p => if i = j then some p else none)
  V := fun _ => V
  see := fun _ p => p
  congruent := fun _ _ _ h => h
  Act := fun _ => A
  Out := fun _ => O
  sys := sys

def disturbArena : Arena BitPair 1 :=
  uniformArena 1 (fun _ _ => ()) (fun _ => disturbSys)

/-- Bounded-memory schedule version of one-copy destructive XOR obstruction. -/
theorem disturb_schedule_no_xor {b : Budget} {t : Nat}
    (c : Candidate disturbArena b t Bool) : ¬ Wins (exactNeed pairXor) c := by
  intro ok
  apply disturb_no_xor_recovery (unroll c.2.read c.2.plan (c.2.init ()))
  intro x
  exact (unroll_runs c.2.read disturbSys c.2.plan (c.2.init ()) x).trans (ok x)

def Bisim {X A O : Type} (sys : ReplySystem X A O) (R : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ a, sys.reply x a = sys.reply y a ∧ R (sys.step x a) (sys.step y a)

theorem drive_bisim {X A O : Type} {m : Nat} (sys : ReplySystem X A O)
    {R : X → X → Prop} (hB : Bisim sys R) :
    ∀ {t : Nat} (c : Schedule A O m t) (z : Fin m) {x y : X},
      R x y → drive sys c z x = drive sys c z y
  | _, .nil, _, _, _, _ => rfl
  | _, .cons now later, z, x, y, hxy => by
    cases e : now z with
    | none => simpa [drive, e] using drive_bisim sys hB later z hxy
    | some v =>
      rcases v with ⟨a, upd⟩
      obtain ⟨hRep, hNext⟩ := hB hxy a
      have hRest := drive_bisim sys hB later (upd (sys.reply y a)) hNext
      simpa [drive, e, hRep] using hRest

theorem same_under_bisim {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) {R : X → X → Prop} (hB : Bisim (a.sys c.1) R)
    {x y : X} (hv : view a c.1 x = view a c.1 y) (hr : R x y) :
    exec c x = exec c y := by
  simp only [exec, memory, hv]
  exact congrArg c.2.read (drive_bisim (a.sys c.1) hB c.2.plan _ hr)

theorem no_call_collision {X : Type} {n : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b 0 Y) (x y : X) (e : view a c.1 x = view a c.1 y) :
    exec c x = exec c y := by
  cases hPlan : c.2.plan
  simp only [exec, memory, hPlan, drive, e]

/-! #### Agent Capability Receipt & Sharp Exact Boundary -/

abbrev AgentWorld := BitPair × Bool

def pubCheck (p : BitPair) : Bool := p.1 == p.2
def authNeed (x : AgentWorld) : Bool := pubCheck x.1 && x.2

def pubView {n : Nat} (i : Fin n) (x : AgentWorld) : BitPair :=
  if i.val = 2 then x.1 else if i.val = 0 then (x.1.1, false) else (false, x.1.2)

def agentSys {n : Nat} (gate : Bool) (i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call =>
    if call then
      if gate && (i.val == 2) then some x.2 else none
    else some (pubCheck (pubView i x))

def agentArena (n : Nat) (gate : Bool) : Arena AgentWorld n :=
  uniformArena n pubView (agentSys gate)

def deniedWorld : AgentWorld := ((false, false), false)
def grantedWorld : AgentWorld := ((false, false), true)

theorem agent_sealed_bisim {n : Nat} (i : Fin n) (gate : Bool)
    (no : gate = false ∨ i.val ≠ 2) :
    Bisim (agentSys gate i) (fun x y => pubView i x = pubView i y) := by
  intro x y rel act
  refine ⟨?_, rel⟩
  cases act with
  | false => exact congrArg (fun p => some (pubCheck p)) rel
  | true =>
    rcases no with rfl | h
    · rfl
    · simp [agentSys, h]

theorem agent_no_grant {n t : Nat} {b : Budget} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (no : gate = false ∨ c.1.val ≠ 2) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := same_under_bisim c (agent_sealed_bisim c.1 gate no)
    (show view (agentArena n gate) c.1 deniedWorld =
      view (agentArena n gate) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_call {b : Budget} {n : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b 0 Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := no_call_collision c deniedWorld grantedWorld rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_memory {b : Budget} {n t : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (ok : Wins (exactNeed authNeed) c) :
    2 ≤ b.slots := by
  have ne : (memory c deniedWorld).val ≠ (memory c grantedWorld).val := by
    intro eq
    have hD : exec c deniedWorld = false := ok deniedWorld
    have hG : exec c grantedWorld = true := ok grantedWorld
    have hEq : exec c deniedWorld = exec c grantedWorld := congrArg c.2.read (Fin.ext eq)
    rw [hEq, hG] at hD
    exact Bool.noConfusion hD
  have hd := (memory c deniedWorld).isLt
  have hg := (memory c grantedWorld).isLt
  omega

def encodeBool {m : Nat} (h : 2 ≤ m) (p : Bool) : Fin m :=
  if p then ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ else ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩

def decodeBool {m : Nat} (i : Fin m) : Bool := i.val == 1

theorem decodeBool_encode {m : Nat} (h : 2 ≤ m) (p : Bool) :
    decodeBool (encodeBool h p) = p := by
  cases p <;> rfl

def idleSched {A O : Type} {m : Nat} : (t : Nat) → Schedule A O m t
  | 0 => .nil
  | t + 1 => .cons (fun _ => none) (idleSched t)

theorem idleSched_mem {X A O : Type} {m : Nat} (s : ReplySystem X A O)
    (x : X) (z : Fin m) (t : Nat) :
    drive s (idleSched t) z x = z := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

def grantWinner (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Candidate (agentArena n true) b t Bool :=
  let i : Fin n := ⟨2, team⟩
  let q : Schedule Bool (Option Bool) b.slots t :=
    match t with
    | t' + 1 =>
      .cons (fun z => some (true, fun out =>
        if (decodeBool z) && (out.getD false) then encodeBool ok true
        else encodeBool ok false)) (idleSched t')
  ⟨i, ⟨fun v => encodeBool ok (pubCheck v), q, decodeBool⟩⟩

theorem agent_access_wins (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Wins (exactNeed authNeed) (grantWinner n b t team ok ht) := by
  intro x
  rcases t with _ | t'
  · exact False.elim (Nat.not_succ_le_zero 0 ht)
  · show decodeBool (drive (agentSys true ⟨2, team⟩) _
        (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) x) = authNeed x
    change decodeBool (drive (agentSys true ⟨2, team⟩) (idleSched t')
      (if decodeBool (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) &&
          ((agentSys true ⟨2, team⟩).reply x true).getD false
       then encodeBool ok true else encodeBool ok false) x) = authNeed x
    rw [idleSched_mem, decodeBool_encode]
    have hView : pubView ⟨2, team⟩ x = x.1 := rfl
    have hRep : (agentSys true ⟨2, team⟩).reply x true = some x.2 := rfl
    rw [hView, hRep]
    show decodeBool (if pubCheck x.1 && x.2 then encodeBool ok true else encodeBool ok false) =
      authNeed x
    cases hc : pubCheck x.1 <;> cases hx : x.2 <;> simp [authNeed, hc, hx, decodeBool_encode]

/-- Necessary and sufficient Agent capability boundary over all 4 structural resources. -/
theorem agent_exact_boundary (n : Nat) (gate : Bool) (b : Budget) (t : Nat) :
    (∃ c : Candidate (agentArena n gate) b t Bool, Wins (exactNeed authNeed) c) ↔
      2 < n ∧ gate = true ∧ 2 ≤ b.slots ∧ 1 ≤ t := by
  constructor
  · rintro ⟨c, ok⟩
    have hGt : gate = true ∧ c.1.val = 2 := by
      by_cases hg : gate = true
      · refine ⟨hg, ?_⟩
        cases hc : decide (c.1.val = 2) with
        | true => exact decide_eq_true_eq.mp hc
        | false =>
          exact False.elim (agent_no_grant c (.inr (fun heq => by
            have hT : decide (c.1.val = 2) = true := decide_eq_true_eq.mpr heq
            rw [hc] at hT
            exact Bool.noConfusion hT)) ok)
      · have hgF : gate = false := by
          cases gate with
          | false => rfl
          | true => exact absurd rfl hg
        exact False.elim (agent_no_grant c (.inl hgF) ok)
    have hN : 2 < n := hGt.2 ▸ c.1.isLt
    have hM : 2 ≤ b.slots := agent_requires_memory c ok
    have hT : 1 ≤ t := by
      cases t with
      | zero => exact False.elim (agent_requires_call c ok)
      | succ t' => exact Nat.succ_le_succ (Nat.zero_le t')
    exact ⟨hN, hGt.1, hM, hT⟩
  · rintro ⟨hN, rfl, hM, hT⟩
    exact ⟨grantWinner n b t hN hM hT, agent_access_wins n b t hN hM hT⟩

def replaySys (v : Bool) {n : Nat} (_i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call => if call then some v else some (pubCheck (pubView _i x))

def replayArena (v : Bool) (n : Nat) : Arena AgentWorld n :=
  uniformArena n pubView (replaySys v)

/-- Replay control: returning an unanchored constant grant `some v` instead of the
    case-bound `x.2` fails across every coalition size, capacity budget, and horizon. -/
theorem agent_replay_no_grant {v : Bool} {n t : Nat} {b : Budget}
    (c : Candidate (replayArena v n) b t Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have hBis : Bisim (replaySys v c.1) (fun x y => pubView c.1 x = pubView c.1 y) := by
    intro x y rel act
    refine ⟨?_, rel⟩
    cases act with
    | false => exact congrArg (fun p => some (pubCheck p)) rel
    | true => rfl
  have eq := same_under_bisim c hBis
    (show view (replayArena v n) c.1 deniedWorld =
      view (replayArena v n) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

/-- Tight signed Bell negative-mass equality witness (re-exporting §8 cleanly). -/
theorem signed_pr_attains_half_scaled :
    sumInt codexSignedPR allAssigns = 16 ∧
    2 * sumWeights (fun σ => intNegPart (codexSignedPR σ)) allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE00 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE01 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE10 allAssigns = 16 ∧
    sumSignedWeighted codexSignedPR corrE11 allAssigns = -16 := by
  have h := pr_box_signed_negative_mass_tight
  exact ⟨h.1, by rw [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Operational

/-! ## 12. Indefinitely Open Alternatives and History-Dependent Interfaces (`v0.9`, ASTRA6.2MAX `OpenTerms`) -/

namespace OpenInterface

/-- Interaction interface where both the legal move menu and reply type may vary arbitrarily
    with the accessible history `h : Node`, without imposing policy complexity bounds. -/
structure HistoryInterface where
  Node : Type
  Move : Node → Type
  Reply : (h : Node) → Move h → Type
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev WorldSource (I : HistoryInterface) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev OpenPolicy (I : HistoryInterface) (Y : Type) := (h : I.Node) → Sum Y (I.Move h)

def runOpen {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y) :
    Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d + 1, h => match p h with
    | .inl y => some y
    | .inr a => runOpen E p d (I.next h a (E h a))

theorem runOpen_zero {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (h : I.Node) :
    runOpen E p 0 h = match p h with | .inl y => some y | .inr _ => none := rfl

theorem runOpen_succ {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (d : Nat) (h : I.Node) :
    runOpen E p (d + 1) h =
      match p h with | .inl y => some y | .inr a => runOpen E p d (I.next h a (E h a)) := rfl

def AgreeDepth {I : HistoryInterface} (E F : WorldSource I) : Nat → I.Node → Prop
  | 0, _ => True
  | d + 1, h => ∀ a, E h a = F h a ∧ AgreeDepth E F d (I.next h a (E h a))

theorem same_decision_of_agree {I : HistoryInterface} {Y : Type}
    (E F : WorldSource I) (p : OpenPolicy I Y) (d : Nat) (h : I.Node)
    (ok : AgreeDepth E F d h) : runOpen E p d h = runOpen F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases e : p h with
    | inl y => simp [runOpen, e]
    | inr a =>
      obtain ⟨eq, rest⟩ := ok a
      simp only [runOpen, e, ← eq]
      exact ih _ rest

def StepInvariant {I : HistoryInterface} (E F : WorldSource I) (R : I.Node → Prop) : Prop :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem agree_all_depths {I : HistoryInterface} {E F : WorldSource I} {R : I.Node → Prop}
    (stepInv : StepInvariant E F R) (d : Nat) (h : I.Node) (initial : R h) :
    AgreeDepth E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    obtain ⟨eq, again⟩ := stepInv h initial a
    exact ⟨eq, ih _ again⟩

theorem answer_unique {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    {a b : Y} (d k : Nat) (h : I.Node)
    (s : runOpen E p d h = some a) (q : runOpen E p k h = some b) : a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [runOpen, e] at s
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ d ih =>
    cases e : p h with
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr a =>
      cases k with
      | zero => simp [runOpen, e] at q
      | succ k =>
        simp only [runOpen, e] at s q
        exact ih _ _ s q

def RecoversAtAnyDepth {I : HistoryInterface} {X Y : Type}
    (E : X → WorldSource I) (h : I.Node) (f : X → Y) : Prop :=
  ∃ p : OpenPolicy I Y, ∀ x, ∃ d, runOpen (E x) p d h = some (f x)

/-- Permanent inability under a preserved invariant, at every finite stopping depth. -/
theorem persistent_inability {I : HistoryInterface} {X Y : Type}
    {E : X → WorldSource I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (stepInv : StepInvariant (E x) (E y) R) :
    ¬ RecoversAtAnyDepth E h f := by
  rintro ⟨p, ok⟩
  obtain ⟨d, doneX⟩ := ok x
  obtain ⟨k, doneY⟩ := ok y
  have eq := same_decision_of_agree (E x) (E y) p d h (agree_all_depths stepInv d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

/-- Depth-dependent open alternatives rule out any finitely issued sound certificate. -/
theorem no_finite_certificate_of_open_alternatives {I : HistoryInterface} {W : Type}
    (E : W → WorldSource I) (P : W → Prop) (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, AgreeDepth (E actual) (E w) d h ∧ ¬ P w)
    (p : OpenPolicy I Bool) (sound : ∀ w d, runOpen (E w) p d h = some true → P w) :
    ∀ d, runOpen (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w, eq, bad⟩ := openFuture d
  exact bad (sound w d ((same_decision_of_agree _ _ p d h eq).symm.trans yes))

abbrev WitnessHistory := List (Nat × Option Bool)

abbrev witnessProtocol : HistoryInterface where
  Node := WitnessHistory
  Move := fun h => Fin (h.length + 1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val, o) :: h

abbrev WitnessMode := Option Nat

def witnessSource (mode : WitnessMode) (b : Bool) : WorldSource witnessProtocol :=
  fun _ a => if mode = some a.val then some b else none

theorem witness_sealed_blind : ¬ RecoversAtAnyDepth (witnessSource none) [] id := by
  apply persistent_inability (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl, trivial⟩

theorem witness_same_prefix (n d : Nat) (b : Bool) (h : WitnessHistory)
    (limit : h.length + d ≤ n) :
    AgreeDepth (witnessSource none b) (witnessSource (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : n ≠ a.val := by omega
    refine ⟨?_, ?_⟩
    · simp [witnessSource, ne]
    · apply ih
      change (h.length + 1) + d ≤ n
      omega

def lastWitnessReply : WitnessHistory → Option Bool
  | [] => none
  | (_, v) :: _ => v

def askNextAddress {Y : Type} (f : Bool → Y) : OpenPolicy witnessProtocol Y := fun h =>
  match lastWitnessReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length, Nat.lt_succ_self _⟩

theorem witness_retrieve {Y : Type} (n k : Nat) (f : Bool → Y) (b : Bool) (h : WitnessHistory)
    (silent : lastWitnessReply h = none) (eq : h.length + k = n) :
    runOpen (witnessSource (some n) b) (askNextAddress f) (k + 1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      simp [witnessSource, yes]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      simp [witnessSource, no]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) (k + 1)
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply]
    exact ih ((h.length, none) :: h) rfl rest

theorem witness_eventually_reads {Y : Type} (n : Nat) (f : Bool → Y) :
    RecoversAtAnyDepth (witnessSource (some n)) [] f :=
  ⟨askNextAddress f, fun b => ⟨n + 1, witness_retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def witnessExhausted (mode : WitnessMode) : Prop :=
  ¬ RecoversAtAnyDepth (witnessSource mode) [] id

theorem witness_cannot_certify_exhaustion (b : Bool) (p : OpenPolicy witnessProtocol Bool)
    (sound : ∀ m d, runOpen (witnessSource m b) p d [] = some true → witnessExhausted m) :
    ∀ d, runOpen (witnessSource none b) p d [] ≠ some true := by
  apply no_finite_certificate_of_open_alternatives
    (fun m => witnessSource m b) witnessExhausted [] none _ p sound
  intro d
  exact ⟨some d, witness_same_prefix d d b [] (by simp),
    fun bad => bad (witness_eventually_reads d id)⟩

def inspectBounded (D : Nat) : OpenPolicy witnessProtocol Bool := fun h =>
  match lastWitnessReply h with
  | some _ => .inl false
  | none =>
    if h.length < D then .inr ⟨h.length, Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : WitnessHistory)
    (e : h.length + k = D) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource none b) (inspectBounded D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    rw [runOpen_zero]
    unfold inspectBounded
    rw [blank]
    simp [no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = D := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [allow]
    have hReply : witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      simp [witnessSource]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource none b) (inspectBounded D) k
      ((h.length, witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some true
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : WitnessHistory)
    (inRange : n < D) (e : h.length + k = n) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource (some n) b) (inspectBounded D) (k + 1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have ok : h.length < D := by omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      simp [witnessSource, yes]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have ok : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      simp [witnessSource, no]
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) (k + 1)
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

def WitnessPermitted (A : Nat → Prop) : WitnessMode → Prop
  | none => True
  | some n => A n

def WitnessSound (A : Nat → Prop) (p : OpenPolicy witnessProtocol Bool) : Prop :=
  ∀ m, WitnessPermitted A m → ∀ b d, runOpen (witnessSource m b) p d [] = some true →
    witnessExhausted m

/-- Exact bounded-coverage threshold: certifying the sealed mode within `D` calls
    succeeds iff the admissibility premise rules out every live address `n ≥ D`. -/
theorem witness_exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : OpenPolicy witnessProtocol Bool, WitnessSound A p ∧
      ∀ b, runOpen (witnessSource none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p, sound, cert⟩ n allowed
    by_cases h : n < D
    · exact h
    · have small : ([] : WitnessHistory).length + D ≤ n := by simp; omega
      have agree := witness_same_prefix n D false [] small
      have eq := same_decision_of_agree _ _ p D [] agree
      have bad := sound (some n) allowed false D (eq.symm.trans (cert false))
      exact False.elim (bad (witness_eventually_reads n id))
  · intro bound
    refine ⟨inspectBounded D, ?_, fun b => inspect_silent D D b [] (Nat.zero_add D) rfl⟩
    intro m legal b d yes
    cases m with
    | none => exact witness_sealed_blind
    | some n =>
      have no := inspect_live D n n b [] (bound n legal) (Nat.zero_add n) rfl
      exact Bool.noConfusion (answer_unique _ _ _ _ _ yes no)

end OpenInterface

/-! ## 13. Separating Know, Accomplish, and Justifiably Certify (`v0.9` Synthesis) -/

namespace CapabilityTriad

open Operational

/-- Actions combining destructive single-bit measurements (`readLeft`, `readRight`)
    with state-setting steering (`setTarget u v`). -/
inductive TriadAct where
  | readLeft
  | readRight
  | setTarget (u v : Bool)

def triadSys : ReplySystem BitPair TriadAct (Option Bool) where
  reply := fun x a => match a with
    | .readLeft => some x.1
    | .readRight => some x.2
    | .setTarget _ _ => none
  step := fun x a => match a with
    | .readLeft => (x.1, false)
    | .readRight => (false, x.2)
    | .setTarget u v => (u, v)

def driveState {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → X
  | _, .nil, _, x => x
  | _, .cons now later, z, x =>
    match now z with
    | none => driveState S later z x
    | some (a, upd) => driveState S later (upd (S.reply x a)) (S.step x a)

def steerTo (u v : Bool) : Schedule TriadAct (Option Bool) 1 1 :=
  .cons (fun _ => some (.setTarget u v, fun _ => 0)) .nil

/-- **Accomplish without Know:** steering every initial two-bit state `(x1, x2)` to `(u, v)`
    succeeds in `1` action on a `1`-slot memory, whereas no adaptive `ReplyTree` at any finite
    depth recovers the initial parity `pairXor` on `triadSys`. -/
theorem accomplish_target_without_knowing_prestate (u v : Bool) :
    (∀ x : BitPair, driveState triadSys (steerTo u v) 0 x = (u, v)) ∧
    (∀ (d : Nat) (s : ReplyTree TriadAct (Option Bool) Bool d),
      ¬ ∀ x : BitPair, evalTree triadSys s x = pairXor x) := by
  refine ⟨fun ⟨_, _⟩ => rfl, ?_⟩
  intro d s hGood
  cases s with
  | done ans =>
    have h00 := hGood (false, false)
    have h01 := hGood (false, true)
    simp only [evalTree] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | ask a f =>
    cases a with
    | readLeft =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | readRight =>
      have h00 := hGood (false, false)
      have h10 := hGood (true, false)
      simp only [evalTree, triadSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)
    | setTarget u' v' =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)

def VerifierSound {Msg : Type} (verify : Bool → Msg → Bool) : Prop :=
  ∀ (w : BitPair) (m : Msg), verify w.1 m = true → w.2 = true

def VerifierComplete {Msg : Type} (verify : Bool → Msg → Bool) (send : BitPair → Msg) : Prop :=
  ∀ w : BitPair, w.2 = true → verify w.1 (send w) = true

/-- **Know without Justifiably Certify (Two-Party `Terms` Gap):**
    Even though `Prover` sees both coordinates of `w : BitPair` and knows `w.2`,
    for any unanchored message type `Msg`, `Verifier` observing only `w.1` cannot have a
    both case-independent sound and complete acceptance test `verify : Bool → Msg → Bool`. -/
theorem know_without_certify_gap (Msg : Type) (verify : Bool → Msg → Bool)
    (send : BitPair → Msg) :
    ¬ (VerifierSound verify ∧ VerifierComplete verify send) := by
  rintro ⟨hSound, hComp⟩
  have hYes : verify false (send (false, true)) = true := hComp (false, true) rfl
  exact absurd (hSound (false, false) (send (false, true)) hYes) (by decide)

def anchoredCheck (w : BitPair) (claimed : Bool) : Bool := claimed == w.2

/-- Positive control: adding a case-anchored check relation makes `1`-bit certification from
    `Prover` (`send w := w.2`) both sound and complete. -/
theorem certify_succeeds_with_anchored_witness :
    (∀ w : BitPair, w.2 = true → anchoredCheck w (Prod.snd w) = true) ∧
    (∀ (w : BitPair) (m : Bool), anchoredCheck w m = true → w.2 = true → m = true) := by
  refine ⟨fun ⟨_, b⟩ hb => by subst hb; rfl, ?_⟩
  intro ⟨_, b⟩ m hChk hb
  subst hb
  cases m <;> simp [anchoredCheck] at hChk ⊢

def postCoupledBit (_ : Bool) (c : Bool) : Bool := !c
def postInertBit (x : Bool) (_ : Bool) : Bool := x

/-- **Operational Self-Certification Limit:** when issuing certificate `c` updates the checked
    post-certification state to `!c`, no `c` satisfies both soundness and completeness with its own
    post-action state. -/
theorem action_coupled_self_certification_blocked (x : Bool) :
    ¬ ∃ c : Bool, (c = true ↔ postCoupledBit x c = true) := by
  rintro ⟨c, hc⟩
  cases c with
  | false => exact Bool.noConfusion (hc.mpr rfl)
  | true => exact Bool.noConfusion (hc.mp rfl)

/-- Positive inert-register control: when certification leaves the target bit intact,
    self-certification succeeds (`c = x`). -/
theorem inert_self_certification_succeeds (x : Bool) :
    ∃ c : Bool, (c = true ↔ postInertBit x c = true) :=
  ⟨x, Iff.rfl⟩

end CapabilityTriad

/-! ## 14. Endogenous Self-Improvement and Mirror Transversality (`v0.9` ASI Synthesis) -/

namespace Endogenous

open Operational

/-- Ambient state `(targetA, targetB, calibrated)`. -/
abbrev AmbientState := Bool × Bool × Bool

inductive WorldAct where
  | probe
  | buildInstrument
  | inspectA

def ambientSys : ReplySystem AmbientState WorldAct (Option Bool) where
  reply := fun s a => match a with
    | .probe => none
    | .buildInstrument => some true
    | .inspectA => if s.2.2 then some s.1 else none
  step := fun s a => match a with
    | .probe => s
    | .buildInstrument => (s.1, s.2.1, true)
    | .inspectA => s

def NoBuildAction {Y : Type} : {d : Nat} → ReplyTree WorldAct (Option Bool) Y d → Prop
  | _, .done _ => True
  | _, .ask .buildInstrument _ => False
  | _, .ask .probe next => ∀ o, NoBuildAction (next o)
  | _, .ask .inspectA next => ∀ o, NoBuildAction (next o)

/-- **Present-Arrangement Blindness:** starting uncalibrated (`s.2.2 = false`), any policy that
    never invokes `.buildInstrument` produces identical outputs on `targetA = false` and `true`. -/
theorem present_arrangement_blind_to_A {Y : Type} {d : Nat}
    (s : ReplyTree WorldAct (Option Bool) Y d) (hNo : NoBuildAction s) (b : Bool) :
    evalTree ambientSys s (false, b, false) = evalTree ambientSys s (true, b, false) := by
  induction d with
  | zero =>
    cases s with
    | done => rfl
  | succ d ih =>
    cases s with
    | done => rfl
    | ask a next =>
      cases a with
      | buildInstrument => exact False.elim hNo
      | probe => exact ih (next none) (hNo none)
      | inspectA => exact ih (next none) (hNo none)

def calibrateAndInspectA : ReplyTree WorldAct (Option Bool) Bool 2 :=
  .ask .buildInstrument (fun _ => .ask .inspectA (fun r => .done (r.getD false)))

/-- **Endogenous Self-Improvement Resolves `targetA`:** legally executing `.buildInstrument`
    followed by `.inspectA` inside `ambientSys` recovers `s.1` from any initial state. -/
theorem endogenous_self_improvement_unlocks_A (s : AmbientState) :
    evalTree ambientSys calibrateAndInspectA s = s.1 := by
  rcases s with ⟨a, b, cal⟩
  cases a <;> rfl

/-- **Structural Limit Surviving Self-Improvement:** every finite adaptive `ReplyTree` over
    all `WorldAct` sequences (including `.buildInstrument` and `.inspectA`) collapses `targetB`
    between `(a, false, cal)` and `(a, true, cal)`. -/
theorem structural_limit_B_survives_all_self_improvement {Y : Type} :
    ∀ (d : Nat) (s : ReplyTree WorldAct (Option Bool) Y d) (a cal : Bool),
      evalTree ambientSys s (a, false, cal) = evalTree ambientSys s (a, true, cal) := by
  intro d
  induction d with
  | zero =>
    intro s a cal
    cases s with
    | done => rfl
  | succ d ih =>
    intro s a cal
    cases s with
    | done => rfl
    | ask act next =>
      cases act with
      | probe => exact ih (next none) a cal
      | buildInstrument => exact ih (next (some true)) a true
      | inspectA =>
        cases cal with
        | false => exact ih (next none) a false
        | true => exact ih (next (some a)) a true

abbrev MirrorState := Bool × Bool

def mirrorInv (s : MirrorState) : MirrorState := (s.1, !s.2)
def echoRep (s : MirrorState) : Bool := s.1
def asymRep (s : MirrorState) : Bool := s.2

theorem echoRep_inv (s : MirrorState) : echoRep (mirrorInv s) = echoRep s := rfl

/-- **Mirror Receipt Transversality (FUGU witness):** pooling `k` copies of `σ`-invariant
    `echoRep` resolves person (`s.1`) yet cannot recover `σ`-anti-invariant handedness (`s.2`). -/
theorem mirror_pooling_cannot_recover_handedness (k : Nat) (dec : (Fin k → Bool) → Bool) :
    ¬ (∀ s : MirrorState, dec (fun _ => echoRep s) = s.2) := by
  intro hGood
  have hF := hGood (false, false)
  have hT := hGood (false, true)
  simp only [echoRep] at hF hT
  rw [hF] at hT
  exact absurd hT (by decide)

theorem mirror_transverse_channel_resolves :
    ∀ s : MirrorState, (echoRep s, asymRep s) = s := by
  intro ⟨p, h⟩
  rfl

end Endogenous
end
end Combined.GenesisOriginal

namespace Combined.Cosmos
section
/-!
Compressed cosmos. Core Lean 4 only.
AuthorityEffect: None. This file does not land in the derivation DAG.

Fresh statements, absorbed from the grok packets and from
`experiments/grok_cosmos` on origin/main:
G01, G02, G03, the G14 covering inequality, G21, and G22.

`g06SheetsDisagree` exhibits the G06 mismatch. It adopts neither sheet.
`g22PairNeG23Pair` exhibits the thrown-out identification of the two pairs.

`S(n)` and `MSS-N` are not defined here.
Kernel axioms are not Terms.
-/



abbrev Difference (X R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

theorem g01DifferenceAndZeroRelation (X R : Type) :
    (Difference X R = (X → X → R)) ∧ (ZeroRelation R = (R → Prop)) :=
  ⟨rfl, rfl⟩

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

theorem g02SamenessIsZero {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) :
    Sameness D Z x y = Z (D x y) := rfl

def sameBit : Bool → Bool → Bool
  | false, false => true
  | true, true => true
  | false, true => false
  | true, false => false

def bitZero (result : Bool) : Prop := result = true

theorem g03DiagonalZeroSeparates {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) {x y : X}
    (diag : Z (D x x)) (off : ¬ Z (D x y)) : x ≠ y := by
  intro same
  cases same
  exact off diag

theorem g03BoolFalseNeTrue :
    false ≠ true :=
  g03DiagonalZeroSeparates sameBit bitZero
    rfl
    (fun h => Bool.noConfusion h)

theorem coveringInequality (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps)
    (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hmul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  omega

theorem coveringExample :
    let N : Nat := 4
    let cellWidth : Int := 3
    let eps : Int := 2
    let L : Int := 12
    cellWidth ≤ 2 * eps ∧
      L ≤ (N : Int) * cellWidth ∧
      0 ≤ (N : Int) ∧
      L ≤ (N : Int) * (2 * eps) := by
  decide

/-- Integer arithmetic only. The value `4` is this sum. -/
def chsh (a b c d : Int) : Int :=
  a + b + c - d

theorem g21 : chsh 1 1 1 (-1) = 4 := by
  unfold chsh
  decide

/-- The sides are `196` and `200`. -/
theorem g22 : (14 : Int) * 14 < 8 * (5 * 5) := by
  decide

/-- Thrown out. The two G06 sheets disagree on `false` against `true`. Neither is adopted. -/
def leftCompare (x _y : Bool) : Bool := x

def ineqCompare (x y : Bool) : Bool := x != y

def countsAsZero (b : Bool) : Prop := b = false

theorem g06SheetsDisagree :
    countsAsZero (leftCompare false true) ∧
      ¬ countsAsZero (ineqCompare false true) := by
  show leftCompare false true = false ∧ ineqCompare false true ≠ false
  decide

/-- Thrown out. The numeral pairs are different comparisons. -/
theorem g22PairNeG23Pair :
    ((14 : Int) * 14, (8 : Int) * ((5 : Int) * 5)) ≠ ((14 : Int), (2 : Int) * 5) := by
  decide
end
end Combined.Cosmos

namespace Combined.Bridge

/-- Cosmos Difference at Type 0 equals GenesisOriginal Difference. -/
theorem cosmos_diff_eq_genesis (X R : Type) :
    Combined.Cosmos.Difference X R = Combined.GenesisOriginal.Difference X R :=
  rfl

/-- Cosmos Sameness at Type 0 equals GenesisOriginal Sameness. -/
theorem cosmos_sameness_eq_genesis {X R : Type}
    (D : Combined.Cosmos.Difference X R) (Z : Combined.Cosmos.ZeroRelation R) (x y : X) :
    Combined.Cosmos.Sameness D Z x y = Combined.GenesisOriginal.Sameness D Z x y :=
  rfl

/-- Cosmos g03DiagonalZeroSeparates is an instance of GenesisOriginal.ne_of_noSameness_local. -/
theorem cosmos_g03_from_genesis_local {X R : Type}
    (D : Combined.Cosmos.Difference X R) (Z : Combined.Cosmos.ZeroRelation R)
    {x y : X} (diag : Z (D x x)) (off : ¬ Z (D x y)) : x ≠ y :=
  Combined.GenesisOriginal.ne_of_noSameness_local diag off

/-- Every GLM.Ground induces reflexive and symmetric GenesisOriginal.Sameness. -/
theorem glm_ground_to_genesis_sameness {R : Type} (G : Combined.GLM.Ground R) :
    (∀ x : G.X, Combined.GenesisOriginal.Sameness G.D G.Z x x) ∧
    (∀ x y : G.X, Combined.GenesisOriginal.Sameness G.D G.Z x y →
      Combined.GenesisOriginal.Sameness G.D G.Z y x) :=
  ⟨G.z_refl, G.z_symm⟩

/-- GenesisOriginal.diag_zero_failure_countermodel / Cosmos G05 cannot inhabit GLM.Ground. -/
theorem genesis_diag_failure_blocks_glm_ground :
    ¬ ∃ (G : Combined.GLM.Ground Unit) (_ : G.X = Unit),
      (∀ x y : G.X, G.D x y = ()) ∧ G.Z = (fun _ => False) := by
  rintro ⟨G, hX, _, hZ⟩
  have x0 : G.X := cast hX.symm ()
  have h := G.z_refl x0
  rw [hZ] at h
  exact h

/-- Embed a GLM.Stage into a GenesisOriginal.Stage and ReportTask. -/
def glmStageToGenesis {R Q : Type} [DecidableEq Q]
    (G : Combined.GLM.Ground R) (st : Combined.GLM.Stage G Q) :
    Combined.GenesisOriginal.Stage.{0, 0} G.X where
  glyphCount := st.glyphs
  Expr := List (Fin st.glyphs)
  rep := st.rep

def glmTask {R Q : Type} [DecidableEq Q]
    (G : Combined.GLM.Ground R) (st : Combined.GLM.Stage G Q) :
    Combined.GenesisOriginal.ReportTask G.X (List (Fin st.glyphs)) Q where
  rep := st.rep
  need := st.need

/-- Any GLM.Obstruction blocks GenesisOriginal.Eliminable on the induced ReportTask. -/
theorem glm_obstruction_blocks_genesis_eliminable {R Q : Type} [DecidableEq Q]
    (G : Combined.GLM.Ground R) (st : Combined.GLM.Stage G Q)
    (h : Combined.GLM.Obstruction G st) :
    ¬ Combined.GenesisOriginal.Eliminable (glmTask G st) := by
  rcases h with ⟨x, y, hRep, hNeed⟩
  exact Combined.GenesisOriginal.not_eliminable_of_obstruction ⟨x, y, hRep, hNeed⟩

/-- GLM.Obstruction is equivalent to Nonempty of GenesisOriginal.Obstruction (choice-free). -/
theorem glm_obstruction_iff_nonempty_genesis {R Q : Type} [DecidableEq Q]
    (G : Combined.GLM.Ground R) (st : Combined.GLM.Stage G Q) :
    Combined.GLM.Obstruction G st ↔
      Nonempty (Combined.GenesisOriginal.Obstruction (glmTask G st)) := by
  constructor
  · rintro ⟨x, y, hRep, hNeed⟩
    exact ⟨⟨x, y, hRep, hNeed⟩⟩
  · rintro ⟨⟨x, y, hRep, hNeed⟩⟩
    exact ⟨x, y, hRep, hNeed⟩

private theorem replicate_inj {α : Type} {a : α} :
    ∀ {m n : Nat}, List.replicate m a = List.replicate n a → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [List.replicate] at h
  | _ + 1, 0, h => by simp [List.replicate] at h
  | m + 1, n + 1, h => by
    simp only [List.replicate, List.cons.injEq] at h
    exact congrArg Nat.succ (replicate_inj h.2)

/-- Unbounded List (Fin 1) in GLM.Stage separates arbitrary m demands with 1 glyph,
    witnessing why GenesisOriginal.HasCapacity (cap := id) requires bounded syntax. -/
theorem glm_unbounded_list_bypasses_capacity (m : Nat) :
    let G : Combined.GLM.Ground (Fin m × Fin m) :=
      { X := Fin m
        D := fun x y => (x, y)
        Z := fun p => p.1 = p.2
        z_refl := fun _ => rfl
        z_symm := fun _ _ h => h.symm }
    let st : Combined.GLM.Stage G (Fin m) :=
      { glyphs := 1
        rep := fun i => List.replicate i.val ⟨0, by decide⟩
        need := id }
    st.glyphs = 1 ∧ Combined.GLM.ObstructionFree G st := by
  intro G st
  refine ⟨rfl, ?_⟩
  intro x y hNe hRep
  apply hNe
  exact Fin.ext (replicate_inj hRep)

/-- Restricting a 1-glyph-per-report Stage to Fin g restores GenesisOriginal.HasCapacity id,
    matching GenesisOriginal.capacity_lower_bound_of_resolves. -/
theorem glm_single_glyph_has_capacity (g : Nat) :
    Combined.GenesisOriginal.HasCapacity id
      ({ glyphCount := g, Expr := Fin g, rep := fun (x : Fin g) => x } :
        Combined.GenesisOriginal.Stage.{0, 0} (Fin g)) :=
  ⟨id, fun _ _ h => h⟩

/-- For m ≥ 2, the 1-glyph List (Fin 1) stage from `glm_unbounded_list_bypasses_capacity`
    violates `GenesisOriginal.HasCapacity id` when embedded via `glmStageToGenesis`. -/
theorem glm_unbounded_list_violates_genesis_hasCapacity (m : Nat) (hm : 2 ≤ m) :
    let G : Combined.GLM.Ground (Fin m × Fin m) :=
      { X := Fin m
        D := fun x y => (x, y)
        Z := fun p => p.1 = p.2
        z_refl := fun _ => rfl
        z_symm := fun _ _ h => h.symm }
    let st : Combined.GLM.Stage G (Fin m) :=
      { glyphs := 1
        rep := fun i => List.replicate i.val ⟨0, by decide⟩
        need := id }
    ¬ Combined.GenesisOriginal.HasCapacity id (glmStageToGenesis G st) := by
  intro G st hCap
  have hBound : m ≤ (glmStageToGenesis G st).glyphCount :=
    Combined.GenesisOriginal.capacity_lower_bound_of_resolves hCap (fun x y hRep =>
      Fin.ext (replicate_inj hRep))
  have hCount : (glmStageToGenesis G st).glyphCount = 1 := rfl
  omega

private def boolGround : Combined.GLM.Ground Bool where
  X := Bool
  D := fun x y => x == y
  Z := fun b => b = true
  z_refl := fun x => by cases x <;> rfl
  z_symm := fun x y h => by cases x <;> cases y <;> simp at h ⊢

/-- `GLM.Lift` does not enforce off-image `none`: we construct a valid `GLM.Lift` from 1 to 2 glyphs
    whose `retract` returns `some 0` on the fresh glyph `1`. -/
theorem glm_lift_allows_off_image_fabrication :
    let a : Combined.GLM.Stage boolGround Bool :=
      { glyphs := 1, rep := fun _ => [⟨0, by decide⟩], need := id }
    let b : Combined.GLM.Stage boolGround Bool :=
      { glyphs := 2
        rep := fun (x : Bool) => if x then [⟨1, by decide⟩] else [⟨0, by decide⟩]
        need := id }
    ∃ l : Combined.GLM.Lift boolGround a b,
      (∀ e : Fin a.glyphs, l.embed e ≠ ⟨1, by decide⟩) ∧
      l.retract ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
  let a : Combined.GLM.Stage boolGround Bool :=
    { glyphs := 1, rep := fun _ => [⟨0, by decide⟩], need := id }
  let b : Combined.GLM.Stage boolGround Bool :=
    { glyphs := 2
      rep := fun (x : Bool) => if x then [⟨1, by decide⟩] else [⟨0, by decide⟩]
      need := id }
  refine ⟨{
    embed := fun _ => ⟨0, by decide⟩
    embedInj := fun x y _ => by
      rcases x with ⟨kx, hkx⟩
      rcases y with ⟨ky, hky⟩
      change kx < 1 at hkx
      change ky < 1 at hky
      have hx0 : kx = 0 := by omega
      have hy0 : ky = 0 := by omega
      subst hx0; subst hy0; rfl
    preserves := fun x y hNe => by
      exfalso
      apply hNe
      cases x <;> cases y <;> rfl
    retract := fun _ => some ⟨0, by decide⟩
    retract_embed := fun e => by
      rcases e with ⟨ke, hke⟩
      change ke < 1 at hke
      have he0 : ke = 0 := by omega
      subst he0; rfl
  }, ?_, rfl⟩
  intro _ hEq
  have hVal : (0 : Nat) = 1 := congrArg Fin.val hEq
  exact Nat.zero_ne_one hVal

/-- In contrast to `glm_lift_allows_off_image_fabrication`, any `GenesisOriginal.LawfulLift`
    whose `embed` misses an expression `e'` is forced to return `none` at `e'`. -/
theorem genesis_lawful_lift_rejects_off_image_fabrication
    {X : Type} {S S' : Combined.GenesisOriginal.Stage.{0, 0} X}
    (l : Combined.GenesisOriginal.LawfulLift S S')
    (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none :=
  Combined.GenesisOriginal.LawfulLift.retract_off_image_none l e' hOut

/-- `Cosmos.chsh 1 1 1 (-1) = 4` sits strictly above `GenesisOriginal.finite_chsh_bound` (`2 * M`)
    for any positive nonnegative weight table `w`. -/
theorem cosmos_chsh_exceeds_genesis_classical_bound
    (w : Combined.GenesisOriginal.Assign → Nat)
    (hPos : 0 < Combined.GenesisOriginal.sumWeights w Combined.GenesisOriginal.allAssigns) :
    let M : Int := (Combined.GenesisOriginal.sumWeights w Combined.GenesisOriginal.allAssigns : Int)
    Combined.GenesisOriginal.sumWeighted w Combined.GenesisOriginal.chshTerm
      Combined.GenesisOriginal.allAssigns ≤ 2 * M ∧
    2 * M < Combined.Cosmos.chsh 1 1 1 (-1) * M := by
  intro M
  refine ⟨(Combined.GenesisOriginal.finite_chsh_bound w Combined.GenesisOriginal.allAssigns).2, ?_⟩
  have hChsh : Combined.Cosmos.chsh 1 1 1 (-1) = 4 := Combined.Cosmos.g21
  rw [hChsh]
  dsimp only [M]
  omega

/-- Preserved negative/killed exhibits from Cosmos (G06, G22 != G23), GLM ({a} 3-way),
    and GenesisOriginal (diag_zero_failure_countermodel). -/
theorem combined_preserved_kills :
    (Combined.Cosmos.countsAsZero (Combined.Cosmos.leftCompare false true) ∧
      ¬ Combined.Cosmos.countsAsZero (Combined.Cosmos.ineqCompare false true)) ∧
    ((14 : Int) * 14, (8 : Int) * ((5 : Int) * 5)) ≠ ((14 : Int), (2 : Int) * 5) ∧
    Combined.GLM.pow2 1 < 3 ∧
    (Combined.GenesisOriginal.NoSameness
      (fun (_ _ : Unit) => ()) (fun (_ : Unit) => False) () () ∧
      (() : Unit) = ()) :=
  ⟨Combined.Cosmos.g06SheetsDisagree, Combined.Cosmos.g22PairNeG23Pair, by decide,
    Combined.GenesisOriginal.diag_zero_failure_countermodel⟩

end Combined.Bridge
