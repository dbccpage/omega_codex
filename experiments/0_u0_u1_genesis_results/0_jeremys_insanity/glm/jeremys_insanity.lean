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

namespace JeremyInsanity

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
    rw [dif_pos (Fin.isLt p)]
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

end JeremyInsanity
