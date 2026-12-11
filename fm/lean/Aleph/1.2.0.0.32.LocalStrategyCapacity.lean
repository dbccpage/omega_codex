import Aleph.«1.2.0.0.53.ProfilePreorderBridge»

/-!
# Aleph.«1.2.0.0.32.LocalStrategyCapacity»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/LocalStrategyCapacity.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.32.LocalStrategyCapacity` is a filing address.
-/


/-!
# Coloured window capacity and the finite-alphabet local strategy class

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, files
* `lean4/Derivation/Pigeonhole.lean` (`nodup_length_le`, `pigeonhole`);
* `lean4/Derivation/CapacityBound.lean` (`encode`, `encode_lt`, `encode_inj`,
  `colourBall`, `colourBall_length`, `colourBall_bounded`, `ViewLocal`,
  `local_view_blind`, `capacity_bound`, `capacity_at_one_colour`,
  `local_view_can_separate`);
* `lean4/Derivation/SeparationCapacity.lean` (`ball`, `profileD`, `depth_d_outrun`:
  already in Omega as `ProfilePreorderAndGenerator`; reused here, not derived again);
* `lean4/Derivation/LocalStrategy.lean` (`ImportDiscipline`, `LocalStrategy`,
  `FiniteDeclaration`, `RecurringImport`, `BaseObstructed`, `Fires`, `ClearsOn`,
  `Clears`, `IdentityGrade`, `OneTimeIdentity`, `fires_every_strategy`,
  `identityGrade_implies_clears`, `strategy_capacity_collision`,
  `finite_local_not_clears`, `finite_local_not_identityGrade`,
  `g1_local_finite_alphabet_class`, `zeroRadiusStrategy`, `boolCode`, `profileCode`,
  `profileCode_lt_eight`, `bare`, `presence`, `presence_eq_bare`, `depthTwo`,
  `perPairFreshMark`, `valued`, `bare_classification`, `presence_classification`,
  `depthTwo_classification`, `depthTwo_clears_n4`, `perPair_recurring`,
  `perPair_identityGrade`, `perPair_not_finite`, `valued_oneTimeIdentity`,
  `valued_not_finite`, `valued_clears`, `bare_not_identityGrade`, `class_nonvacuity`);
* `lean4/Derivation/G1Class.lean` (`local_strategy_cycle_impossible`,
  `g1_class_exclusion`, `clears_does_not_imply_not_fires`);
* `research/limit_and_observer/CLAIM_LEDGER.md` (row LO-11), `FINDINGS.md` (section
  LIM-G) and the header of `lean/LimitObserver.lean`, which record the `2 ^ w`
  signature threshold as a Python computation at widths 1 to 3 and as an OPEN Lean
  obligation.

This is a Lean 4.33 core-only reconstruction that imports `ProfilePreorderAndGenerator`
and reuses its `pigeonhole_inj_le`, `ball`, `ball_length`, `reflState`, `profile1`,
`profileD`, `depth_d_outrun` and `depth1_obstructions_are_exactly_middle_pairs`.

## Provenance: what follows the source text closely

* Carried with the source definition unchanged: `colourBall`, `BaseObstructed` (its four
  fields), `ClearsOn`, `Clears`, `IdentityGrade`, `boolCode`, `profileCode`, and the
  fields `colour` and `view` of `LocalStrategy`. `colourBall_length` is carried with
  the source statement and derivation.
* Carried with the source statement and a new derivation: `encode_lt`, `encode_inj`.
  `encode` has the values of the source recursion and is written here as one fold; the
  step that recovers a digit is `digit_split`, which the source does not have.
* Same statement shape with a changed class (see Differences): `local_view_blind`,
  `capacity_bound`, `strategy_capacity_collision`, `finite_local_not_clears`,
  `identityGrade_implies_clears`.
* Everything else is new or restated. Measured at the time of writing by exact
  comparison of trimmed lines, comments excluded, against the four source Lean files
  named above: 116 of 655 code lines (17.7 percent) equal a source line; 52 (7.9
  percent) when lines shorter than 12 characters, which are single tactics such as
  `omega` and `constructor`, are left out. The 52 are the definition and statement
  lines of the declarations listed in this section, the first lines of theorems that
  keep a source name (`g1_class_exclusion`, the classification theorems,
  `class_nonvacuity`, `clears_does_not_imply_not_fires`) and of `FiniteDeclaration` and
  `depthTwo`, and about ten one-line steps inside derivations.

Layer: structural obstruction over a declared comparison class. Everything here is
finite counting on `Nat`. It is not an operational specification of repair or of
import, it is not a performed witnessing, and it says nothing about any view or
strategy outside the declared class.

## The bound, with task, comparison class and cost measure

* Task (view form): separate every pair of distinct deep indices `d < i`, `i + d < n`
  of the chain `{0, ..., n}`. Task (strategy form): `ClearsOn S n`, that is, give
  different view values to every pair of distinct chain points with the same depth-one
  profile `profile1 (reflState n)` (`BaseObstructed`); `Clears S` asks this at every `n`.
* Comparison class: views that, on the deep interior, factor through the radius-`d`
  colour window (`ViewLocal v colour d n`) of a colouring whose values on the carrier
  `{0, ..., n}` are below `k`. Strategy form: `LocalStrategy d` with
  `FiniteDeclaration k`, one `k` for every chain length.
* Cost measure: the alphabet size `k` at a fixed radius `d`.
* Bound: inside the class the task fails once `k ^ (2 * d + 1) + 2 * d + 2 ≤ n`
  (`capacity_bound`, `strategy_capacity_collision`, `g1_class_exclusion`). In cost
  form: clearing chain length `n` needs `n < k ^ (2 * d + 1) + 2 * d + 2`
  (`clearing_alphabet_lower_bound`).
* What is and is not claimed about exactness: at radius `0` the threshold `k + 2` is
  exact for every `k ≥ 1` (`local_view_can_separate`, `radius_zero_minimum_alphabet`).
  At `k = 2` it is attained at radius 1 in the view form
  (`radius_one_separates_below_threshold`, no deep collision at `n = 11`) and at radius
  2 by a member of the strategy class (`radiusTwo_classification`: `radiusTwoMember`
  clears exactly the chain lengths `n < 38`). For other `k` and `d` no matching
  construction is carried. The bound is a bound for the whole class, not the failure
  point of a given member: `depthTwo` (8 colours, radius 1) stops clearing at `n = 5`,
  far below `8 ^ 3 + 4`.

The same counting gives the `2 ^ w` signature bound: `n` signatures of width `w` with
`2 ^ w < n` contain two equal ones (`signature_capacity`), and `2 ^ w` is the exact
threshold (`signature_capacity_exact`). Task: pairwise distinct signatures on `n`
indices; class: maps into length-`w` `Bool` lists; cost: the width `w`.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`, `M3_step_history_dynamics`: inherited through
  `reflState`, the `Nat`-indexed iteration of the supplied rule `stepRefl`, and its
  readout `profile1`. They enter in `BaseObstructed`, `structuralColour` and
  `window_on_chain`.
* Chosen carrier: chain indices in `Nat`, stage carrier `{0, ..., n}`; colours in `Nat`;
  strategy views in `Nat` (`capacity_bound` allows any view type).
* Chosen readout: the inherited obstruction is equality of `profile1 (reflState n)`;
  the window is Omega's `ball i d`, built with truncated subtraction.
* Chosen cost measure: alphabet size `k`; width `w` for signatures.
* Supplied data: the five named strategies; the colouring `deBruijnColour`; and the
  radius-two member `radiusTwoMember` with its word `radiusTwoColour` and its table
  `radiusTwoCentre`.
* Decidable equality and order of `Nat` (core instances) for the bounded search in
  `collision_of_lt`.

## Differences from the source (restated)

1. Pigeonhole. The source derives `pigeonhole` (a map of `B + 1` indices into `B`
   values collides) from its own list-counting lemma `nodup_length_le`. That lemma has
   the content of Omega's `pigeonhole_inj_le` and is not carried. `collision_of_lt` is
   the collision form for any `M < N`, with an ordered pair, obtained from
   `pigeonhole_inj_le` by a bounded search; `collision_forced_iff` adds that `M < N` is
   exact. Omega already has a collision statement for maps `Fin n → Fin m`
   (`WitnessedDifference.ObserverResolution.pigeonhole_resolution_limit`); the
   `Nat`-indexed, bound-guarded form used below was not stated.
2. Locality. The source `ViewLocal` asks `v i = g (colourBall colour i d)` at every
   index. Because `ball i d` starts at the truncated `i - d`, all indices `i ≤ d` share
   one window (`ball_left_clipped`), so for `d ≥ 2` every such view has `v 1 = v 2`,
   and `1, 2` is an inherited obstructed pair once `3 ≤ n`
   (`all_index_locality_collapses`). For radius at least 2 the source exclusion
   therefore holds with its finite-alphabet hypothesis idle. Here `ViewLocal` takes the
   chain length and asks for the factorisation on the deep interior only, where the
   window is the symmetric one (`mem_ball_iff`). The class is larger, so the exclusion
   stated here implies the source one, and `valued d` shows that a clearing strategy
   exists at every radius once the alphabet is unbounded.
3. Colour bound. The source bounds `colour x` at every `x`; here only on the carrier
   `x ≤ n`, both in `capacity_bound` and in `FiniteDeclaration`.
4. `capacity_bound` is split: `colour_window_collision` is the view-free window
   statement, and the view type is arbitrary.
5. Below-threshold witness. The source `local_view_can_separate` is the single
   instance `k = 2`, `d = 0`, `n = 3`, and its docstring files it under locality. Here
   it is every `k ≥ 1` at radius 0 as an exact criterion at all `n`, with a radius-one
   instance added; the locality and colour-bound hypotheses get their own fixtures.
   The source `capacity_at_one_colour` concludes an equation between two values of a
   constant view and is not carried.
6. Import label. The source `LocalStrategy` has a field `importDiscipline` that no
   hypothesis reads. `RecurringImport` and `OneTimeIdentity` are values of that label.
   The field, both predicates and every conjunct mentioning them are not carried.
7. Firing. The source `Fires S` never reads `S`; `fires_every_strategy` is a fact about
   the chain. No statement here says that a strategy fires. The chain fact is
   `inherited_obstruction_iff`: an inherited obstructed pair exists exactly when
   `3 ≤ n`.
8. Class exclusion. The source `g1_class_exclusion` is
   `Fires S ∧ ¬ Clears S ∧ ¬ (Fires S ∧ Clears S ∧ ¬ RecurringImport S)`; its last
   conjunct follows from the second, and `local_strategy_cycle_impossible` is that
   conjunct alone. Carried instead: failure to clear at every chain length from the
   threshold on, `¬ Clears S` and `¬ IdentityGrade S`, each for a member of the class.
9. Named strategies. Source `presence` is `bare` by definition; here `presence`
   carries the profile code plus an explicit presence bit (16 colours) and
   `presence_same_kernel` states that it identifies exactly the pairs `bare`
   identifies. Source `perPairFreshMark` has the colour and view of `valued` and
   differs only in the label; it is restated as `stagewiseFreshMark`, the colouring
   `x % (n - 1)` at stage `n`, which clears with `n - 1` colours at stage `n`, is not
   identity-grade and has no bound valid for all `n`. `valued` is given at every
   radius. The classifications carry exact clearing thresholds (`bare`: `n < 3`;
   `depthTwo`: `n ≤ 4`) and not only `¬ Clears`.
10. `clears_does_not_imply_not_fires` names one pair that the clearing view separates
    and that is still an inherited obstruction, instead of a conjunction of two
    unrelated facts.
11. The `2 ^ w` bound has no Lean statement in the source. It is stated for abstract
    width-`w` signatures; the source reader, selection and aggregation machinery is
    not carried.
12. `radiusTwoMember`, `radiusTwo_classification` and `digit_split` have no source
    counterpart.

## Left out, OPEN and OWED

* OWE-07 and OWE-13 stay OWED. Nothing here derives acquisition or invocation of a
  rule, or persistence of a repair. The module narrows both by excluding one declared
  class; strategies with a growing or unbounded alphabet (`stagewiseFreshMark`,
  `valued`) and views that are not window-local (`locality_needed`) are outside it and
  are not excluded.
* A matching construction for the threshold at general `k` and `d` is not carried:
  exactness is stated at radius 0 and, for two colours, at radii 1 and 2 only.
* For radius `d ≥ 3` no member with a view that is not constant is exhibited; the
  inhabitant given by `class_nonvacuity` at every radius is constant.
* The source Python receipt for the class (`code/derivation/g1_class_receipt.py`,
  `local_strategy.py`) and the width-only countermodel (already
  `MinimalSeparation.collapsed4_of_no_insts`) are not carried.
* The radius-one correspondence with `profile2` at general `n` is not an open
  residual: it is `radius_one_agrees_with_sealed_depth2` in Omega and in the source
  Lean, and the source note that listed it open withdrew that sentence.

## Negative fixtures

* `collision_forced_iff`, `signature_capacity_exact`: at `N ≤ M`, respectively
  `n ≤ 2 ^ w`, an explicit map without collision.
* `colour_bound_needed`: threshold reached, window-local view, colouring not bounded
  by `k`, no deep collision.
* `locality_needed`: threshold reached, one colour, view not window-local, no deep
  collision.
* `local_view_can_separate`, `radius_one_separates_below_threshold`: bounded colouring
  and window-local view below the threshold, no deep collision.
* `all_index_locality_collapses`: the defect of all-index locality.
* `stagewise_classification`, `valued_classification`: clearing strategies outside the
  finite class; `class_nonvacuity`: the class is inhabited at every radius and `k ≥ 1`
  (by a constant member), and members at radius 1 and radius 2 clear a chain length at
  which an inherited obstruction exists.
* `radiusTwo_classification`: a two-colour radius-two member whose colouring and view
  are not constant clears every chain length below the threshold and none from it on.
-/
set_option autoImplicit false

namespace OmegaCodex.LocalStrategyCapacity

open OmegaCodex.ProfilePreorderAndGenerator

/-! ## 1. Collision form of the pigeonhole -/

/-- Collision form of `pigeonhole_inj_le`: a map of the indices below `N` into values
below `M`, with `M < N`, takes one value at two indices `p < q < N`. The inner
existential is written with each binder guarded by its bound so that the bounded search
is decidable in core; no excluded middle is used. -/
theorem collision_of_lt (N M : Nat) (f : Nat → Nat)
    (hbound : ∀ x, x < N → f x < M) (hlt : M < N) :
    ∃ p q, p < q ∧ q < N ∧ f p = f q := by
  have hex : ∃ p, p < N ∧ ∃ q, q < N ∧ (p ≠ q ∧ f p = f q) := by
    refine Decidable.byContradiction (fun hcon => ?_)
    have hinj : ∀ x, x < N → ∀ y, y < N → f x = f y → x = y := by
      intro x hx y hy hxy
      exact Decidable.byContradiction (fun hne => hcon ⟨x, hx, y, hy, hne, hxy⟩)
    have hle := pigeonhole_inj_le N M f hbound hinj
    omega
  obtain ⟨p, hp, q, hq, hne, heq⟩ := hex
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨p, q, h, hq, heq⟩
  · exact ⟨q, p, h, hp, heq.symm⟩

/-- A collision is forced for every bounded map exactly when `M < N`. At `N ≤ M` the
identity map is bounded and has no collision, so neither hypothesis of
`collision_of_lt` can be weakened. -/
theorem collision_forced_iff (N M : Nat) :
    (∀ f : Nat → Nat, (∀ x, x < N → f x < M) → ∃ p q, p < q ∧ q < N ∧ f p = f q) ↔
      M < N := by
  constructor
  · intro h
    rcases Nat.lt_or_ge M N with hlt | hge
    · omega
    · obtain ⟨p, q, hpq, _, heq⟩ :=
        h (fun x => x) (fun x hx => Nat.lt_of_lt_of_le hx hge)
      have hpq' : p = q := heq
      omega
  · intro hlt f hbound
    exact collision_of_lt N M f hbound (by omega)

/-! ## 2. Base-`k` code of a bounded list -/

/-- Base-`k` positional code of a list of naturals, first entry lowest: one fold that
shifts the code of the tail by one digit and adds the head. -/
def encode (k : Nat) (l : List Nat) : Nat :=
  l.foldr (fun x acc => acc * k + x) 0

/-- A last digit below `k` and the remaining digits are determined by the number:
`a * k + x = b * k + y` with `x, y < k` gives `a = b` and `x = y`. -/
theorem digit_split (k a b x y : Nat) (hx : x < k) (hy : y < k)
    (h : a * k + x = b * k + y) : a = b ∧ x = y := by
  have key : ∀ a c x y : Nat, x < k → a * k + x = (a + c) * k + y → c = 0 := by
    intro a c x y hx h
    rw [Nat.add_mul] at h
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · exact h0
    · have hck : k ≤ c * k := Nat.le_mul_of_pos_left k hpos
      omega
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨c, rfl⟩ := Nat.le.dest hab
    have hc := key a c x y hx h
    subst hc
    rw [Nat.add_zero] at h
    exact ⟨rfl, by omega⟩
  · obtain ⟨c, rfl⟩ := Nat.le.dest hba
    have hc := key b c y x hy h.symm
    subst hc
    rw [Nat.add_zero] at h
    exact ⟨rfl, by omega⟩

/-- A list of length `m` with entries below `k` has a code below `k ^ m`. -/
theorem encode_lt (k : Nat) (l : List Nat) (h : ∀ x ∈ l, x < k) :
    encode k l < k ^ l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x t ih =>
      have hx : x < k := h x (List.mem_cons_self ..)
      have ht : encode k t + 1 ≤ k ^ t.length :=
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hshift : (encode k t + 1) * k ≤ k ^ t.length * k := Nat.mul_le_mul_right k ht
      rw [Nat.add_mul, Nat.one_mul] at hshift
      show encode k t * k + x < k ^ t.length * k
      omega

/-- Two lists of the same length with entries below `k` and the same code are equal. -/
theorem encode_inj (k : Nat) (l m : List Nat) (hlen : l.length = m.length)
    (hl : ∀ x ∈ l, x < k) (hm : ∀ x ∈ m, x < k) (h : encode k l = encode k m) :
    l = m := by
  induction l generalizing m with
  | nil =>
      cases m with
      | nil => rfl
      | cons y u => exact absurd hlen.symm (Nat.succ_ne_zero _)
  | cons x t ih =>
      cases m with
      | nil => exact absurd hlen (Nat.succ_ne_zero _)
      | cons y u =>
          have hsplit := digit_split k (encode k t) (encode k u) x y
            (hl x (List.mem_cons_self ..)) (hm y (List.mem_cons_self ..)) h
          have htail : t = u := ih u (Nat.succ.inj hlen)
            (fun z hz => hl z (List.mem_cons_of_mem x hz))
            (fun z hz => hm z (List.mem_cons_of_mem y hz)) hsplit.1
          rw [hsplit.2, htail]

/-! ## 3. Windows on the chain and window-local views -/

/-- For `d ≤ i`, Omega's `ball i d` lists exactly the indices within distance `d` of
`i`. -/
theorem mem_ball_iff (i d x : Nat) (hlo : d ≤ i) :
    x ∈ ball i d ↔ i ≤ x + d ∧ x ≤ i + d := by
  unfold ball
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t < 2 * d + 1 := List.mem_range.mp ht
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x + d - i, List.mem_range.mpr (by omega), by omega⟩

/-- For `i ≤ d` the window does not depend on `i`: truncated subtraction starts it at
`0`. This is why locality is asked on the deep interior only. -/
theorem ball_left_clipped (i d : Nat) (h : i ≤ d) : ball i d = ball 0 d := by
  unfold ball
  have h1 : i - d = 0 := by omega
  have h2 : 0 - d = 0 := by omega
  rw [h1, h2]

/-- A window with `d ≤ i` and `i + d < n` lies on the reflective chain: each of its
points is a chain point of `reflState n` and has its successor edge there. Every deep
window is of this kind. -/
theorem window_on_chain (n i d : Nat) (hlo : d ≤ i) (hhi : i + d < n) :
    ∀ x ∈ ball i d, x ∈ (reflState n).data ∧ (x, x + 1) ∈ (reflState n).rel := by
  intro x hx
  have hb := (mem_ball_iff i d x hlo).mp hx
  rw [reflective_chain_is_initial_segment, reflective_chain_successor_relation]
  exact ⟨List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩⟩

/-- The radius-`d` colour window at `i`: the colours along `ball i d`. -/
def colourBall (colour : Nat → Nat) (i d : Nat) : List Nat :=
  (ball i d).map colour

/-- A colour window has `2 * d + 1` entries. -/
theorem colourBall_length (colour : Nat → Nat) (i d : Nat) :
    (colourBall colour i d).length = 2 * d + 1 := by
  unfold colourBall
  rw [List.length_map, ball_length]

/-- If the colours on the carrier `{0, ..., n}` are below `k`, so are the entries of
every window that lies on the carrier. -/
theorem colourBall_bounded (colour : Nat → Nat) (k n i d : Nat)
    (hk : ∀ x, x ≤ n → colour x < k) (hlo : d ≤ i) (hhi : i + d ≤ n) :
    ∀ z ∈ colourBall colour i d, z < k := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  have hb := (mem_ball_iff i d x hlo).mp hx
  exact hk x (by omega)

/-- Window locality at chain length `n`: on the deep interior `d < i`, `i + d < n` the
view factors through the radius-`d` colour window. Restated: the source asks this at
every index; see `all_index_locality_collapses`. -/
def ViewLocal {β : Type} (v : Nat → β) (colour : Nat → Nat) (d n : Nat) : Prop :=
  ∃ g : List Nat → β, ∀ i, d < i → i + d < n → v i = g (colourBall colour i d)

/-- A window-local view takes one value at two deep indices with the same colour
window. -/
theorem local_view_blind {β : Type} {v : Nat → β} {colour : Nat → Nat} {d n i j : Nat}
    (hloc : ViewLocal v colour d n)
    (hi0 : d < i) (hi1 : i + d < n) (hj0 : d < j) (hj1 : j + d < n)
    (hball : colourBall colour i d = colourBall colour j d) : v i = v j := by
  obtain ⟨g, hg⟩ := hloc
  rw [hg i (by omega) (by omega), hg j (by omega) (by omega), hball]

/-! ## 4. The capacity bound -/

/-- Window pigeonhole. If the colours on `{0, ..., n}` are below `k` and
`k ^ (2 * d + 1) + 2 * d + 2 ≤ n`, two distinct deep indices have the same radius-`d`
colour window. The count `k ^ (2 * d + 1)` is the number of codes of a window, and the
deep interior holds `n - 2 * d - 1` indices. No view is mentioned. -/
theorem colour_window_collision (colour : Nat → Nat) (k d n : Nat)
    (hk : ∀ x, x ≤ n → colour x < k)
    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :
    ∃ i j, i < j ∧ d < i ∧ j + d < n ∧
      colourBall colour i d = colourBall colour j d := by
  have hbd : ∀ t, t < k ^ (2 * d + 1) + 1 →
      ∀ z ∈ colourBall colour (d + 1 + t) d, z < k :=
    fun t ht => colourBall_bounded colour k n (d + 1 + t) d hk (by omega) (by omega)
  have hcode : ∀ t, t < k ^ (2 * d + 1) + 1 →
      encode k (colourBall colour (d + 1 + t) d) < k ^ (2 * d + 1) := by
    intro t ht
    have hlt := encode_lt k (colourBall colour (d + 1 + t) d) (hbd t ht)
    rw [colourBall_length] at hlt
    exact hlt
  obtain ⟨p, q, hpq, hq, heq⟩ :=
    collision_of_lt (k ^ (2 * d + 1) + 1) (k ^ (2 * d + 1))
      (fun t => encode k (colourBall colour (d + 1 + t) d)) hcode (Nat.lt_succ_self _)
  refine ⟨d + 1 + p, d + 1 + q, by omega, by omega, by omega, ?_⟩
  refine encode_inj k _ _ ?_ (hbd p (by omega)) (hbd q hq) heq
  rw [colourBall_length, colourBall_length]

/-- The coloured capacity bound. Colours on the carrier below `k`, a view that is
window-local of radius `d`, and `k ^ (2 * d + 1) + 2 * d + 2 ≤ n` give two distinct
deep indices with equal view values. Task, comparison class and cost measure are in the
module header. Each hypothesis has a fixture below. -/
theorem capacity_bound {β : Type} (colour : Nat → Nat) (v : Nat → β) (k d n : Nat)
    (hk : ∀ x, x ≤ n → colour x < k)
    (hloc : ViewLocal v colour d n)
    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :
    ∃ i j, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n ∧ v i = v j := by
  obtain ⟨i, j, hij, hi, hj, hball⟩ :=
    colour_window_collision colour k d n hk (by omega)
  exact ⟨i, j, by omega, hi, by omega, by omega, hj,
    local_view_blind hloc hi (by omega) (by omega) hj hball⟩

/-! ## 5. Fixtures: no hypothesis of the bound is idle -/

/-- Over the unbounded colouring `x ↦ x` the point code `i ↦ i` is window-local at
every radius and chain length: the first entry of a deep window is `i - d`. -/
theorem point_code_local (d n : Nat) :
    ViewLocal (fun i : Nat => i) (fun x : Nat => x) d n := by
  refine ⟨fun l => l.headD 0 + d, ?_⟩
  intro i hi _
  have hhead : (colourBall (fun x => x) i d).headD 0 = i - d := by
    unfold colourBall ball
    rw [List.range_succ_eq_map]
    rfl
  show i = (colourBall (fun x => x) i d).headD 0 + d
  rw [hhead]
  omega

/-- The colour bound is needed. At every `k`, `d` and every `n` that has reached the
threshold, the colouring `x ↦ x` with the point code as view is window-local, is not
bounded by `k` on the carrier, and has no deep collision: the other two hypotheses of
`capacity_bound` hold and its conclusion fails. -/
theorem colour_bound_needed (k d n : Nat) (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :
    ∃ colour v : Nat → Nat, ViewLocal v colour d n ∧
      ¬ (∀ x, x ≤ n → colour x < k) ∧
      ¬ ∃ i j, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n ∧ v i = v j := by
  have hno : ¬ ∃ i j : Nat, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n ∧ i = j := by
    rintro ⟨i, j, hne, _, _, _, _, heq⟩
    exact hne heq
  exact ⟨fun x => x, fun i => i, point_code_local d n,
    fun hk => hno (capacity_bound (fun x => x) (fun i => i) k d n hk
      (point_code_local d n) hn), hno⟩

/-- Locality is needed. At every `d` and every `n` that has reached the threshold for
one colour, the constant colouring with the point code as view is bounded by `1`, is
not window-local, and has no deep collision: the other two hypotheses of
`capacity_bound` hold and its conclusion fails. -/
theorem locality_needed (d n : Nat) (hn : 1 ^ (2 * d + 1) + 2 * d + 2 ≤ n) :
    ∃ colour v : Nat → Nat, (∀ x, x ≤ n → colour x < 1) ∧ ¬ ViewLocal v colour d n ∧
      ¬ ∃ i j, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n ∧ v i = v j := by
  have hno : ¬ ∃ i j : Nat, i ≠ j ∧ d < i ∧ i + d < n ∧ d < j ∧ j + d < n ∧ i = j := by
    rintro ⟨i, j, hne, _, _, _, _, heq⟩
    exact hne heq
  exact ⟨fun _ => 0, fun i => i, fun _ _ => Nat.zero_lt_one,
    fun hloc => hno (capacity_bound (fun _ => 0) (fun i => i) 1 d n
      (fun _ _ => Nat.zero_lt_one) hloc hn), hno⟩

/-- The residues modulo `k` of `1, ..., k` are pairwise distinct. -/
theorem mod_separates (k i j : Nat) (hi0 : 0 < i) (hi : i ≤ k) (hj0 : 0 < j) (hj : j ≤ k)
    (h : i % k = j % k) : i = j := by
  have hmod : ∀ x, x ≤ k → (x < k ∧ x % k = x) ∨ (x = k ∧ x % k = 0) := by
    intro x hx
    rcases Nat.lt_or_ge x k with hlt | hge
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · have hxk : x = k := Nat.le_antisymm hx hge
      exact Or.inr ⟨hxk, by rw [hxk]; exact Nat.mod_self k⟩
  rcases hmod i hi with ⟨_, hi'⟩ | ⟨_, hi'⟩ <;>
    rcases hmod j hj with ⟨_, hj'⟩ | ⟨_, hj'⟩ <;>
      rw [hi', hj'] at h <;> omega

/-- The threshold is needed, and at radius 0 it is exact for every `k ≥ 1`: the
colouring `x % k` with itself as view is bounded by `k` and window-local, and it has a
deep collision at chain length `n` exactly when `n` reaches the threshold of
`capacity_bound` at `d = 0`, which is `k + 2`. Restated: the source gives only the
single instance `k = 2`, `n = 3`. -/
theorem local_view_can_separate (k : Nat) (hk : 0 < k) :
    ∃ colour v : Nat → Nat, (∀ x, colour x < k) ∧ (∀ n, ViewLocal v colour 0 n) ∧
      ∀ n, (∃ i j, i ≠ j ∧ 0 < i ∧ i + 0 < n ∧ 0 < j ∧ j + 0 < n ∧ v i = v j) ↔
        k ^ (2 * 0 + 1) + 2 * 0 + 2 ≤ n := by
  have hpow : k ^ (2 * 0 + 1) = k := Nat.pow_one k
  have hloc : ∀ n, ViewLocal (fun x => x % k) (fun x => x % k) 0 n :=
    fun _ => ⟨fun l => l.headD 0, fun _ _ _ => rfl⟩
  refine ⟨fun x => x % k, fun x => x % k, fun x => Nat.mod_lt x hk, hloc, ?_⟩
  intro n
  rw [hpow]
  constructor
  · rintro ⟨i, j, hne, hi0, hi1, hj0, hj1, heq⟩
    rcases Nat.lt_or_ge n (k + 2) with hn | hn
    · exact absurd (mod_separates k i j hi0 (by omega) hj0 (by omega) heq) hne
    · omega
  · intro hn
    exact capacity_bound (fun x => x % k) (fun x => x % k) k 0 n
      (fun x _ => Nat.mod_lt x hk) (hloc n) (by omega)

/-- A two-colour table on the positions `1, ..., 10`: `0 0 0 1 0 1 1 1 0 0`. Its eight
windows of length 3 are the eight binary words of length 3. -/
def deBruijnColour (x : Nat) : Nat :=
  if x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 then 1 else 0

/-- The threshold is needed at radius 1 as well: with `k = 2` and `d = 1` the threshold
is `12`, and at `n = 11` the table `deBruijnColour` with the window code as view has no
deep collision. -/
theorem radius_one_separates_below_threshold :
    ∃ colour v : Nat → Nat, (∀ x, x ≤ 11 → colour x < 2) ∧ ViewLocal v colour 1 11 ∧
      11 + 1 = 2 ^ (2 * 1 + 1) + 2 * 1 + 2 ∧
      ¬ ∃ i j, i ≠ j ∧ 1 < i ∧ i + 1 < 11 ∧ 1 < j ∧ j + 1 < 11 ∧ v i = v j := by
  have hdec : ∀ i, i < 10 → ∀ j, j < 10 → (1 < i ∧ 1 < j ∧ i ≠ j) →
      encode 2 (colourBall deBruijnColour i 1) ≠
        encode 2 (colourBall deBruijnColour j 1) := by
    decide
  refine ⟨deBruijnColour, fun i => encode 2 (colourBall deBruijnColour i 1), ?_,
    ⟨encode 2, fun _ _ _ => rfl⟩, by decide, ?_⟩
  · intro x _
    unfold deBruijnColour
    split <;> omega
  · rintro ⟨i, j, hne, hi0, hi1, hj0, hj1, heq⟩
    exact hdec i (by omega) j (by omega) ⟨hi0, hj0, hne⟩ heq

/-! ## 6. The strategy class -/

/-- A radius-`d` strategy: for each chain length `n` a colouring and a view, with the
view window-local of radius `d` on the deep interior. Restated: the source field
`importDiscipline`, a label that no hypothesis reads, is not carried. -/
structure LocalStrategy (d : Nat) where
  colour : Nat → Nat → Nat
  view : Nat → Nat → Nat
  locality : ∀ n, ViewLocal (view n) (colour n) d n

/-- One `k` bounds the colours on the carrier `{0, ..., n}` at every chain length. -/
def FiniteDeclaration {d : Nat} (k : Nat) (S : LocalStrategy d) : Prop :=
  ∀ n x, x ≤ n → S.colour n x < k

/-- Two distinct points of the chain `{0, ..., n}` with the same depth-one profile.
The predicate reads `reflState n` only; no strategy enters. -/
structure BaseObstructed (n i j : Nat) : Prop where
  left_mem : i ≤ n
  right_mem : j ≤ n
  distinct : i ≠ j
  same_profile : profile1 (reflState n) i = profile1 (reflState n) j

/-- The view at chain length `n` separates every inherited obstructed pair. -/
def ClearsOn {d : Nat} (S : LocalStrategy d) (n : Nat) : Prop :=
  ∀ i j, BaseObstructed n i j → S.view n i ≠ S.view n j

/-- The view clears at every chain length. -/
def Clears {d : Nat} (S : LocalStrategy d) : Prop :=
  ∀ n, ClearsOn S n

/-- The view separates every pair of distinct chain points at every chain length. -/
def IdentityGrade {d : Nat} (S : LocalStrategy d) : Prop :=
  ∀ n i j, i ≤ n → j ≤ n → i ≠ j → S.view n i ≠ S.view n j

/-- The inherited obstructed pairs are the pairs of distinct middle points, by Omega's
`depth1_obstructions_are_exactly_middle_pairs`. -/
theorem baseObstructed_iff (n i j : Nat) :
    BaseObstructed n i j ↔ (i ≠ j ∧ 1 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j < n) := by
  constructor
  · rintro ⟨hi, hj, hne, hp⟩
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact absurd (by omega : i = j) hne
    · exact ⟨hne,
        (depth1_obstructions_are_exactly_middle_pairs n i j hpos hi hj hne).mp hp⟩
  · rintro ⟨hne, h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, hne,
      (depth1_obstructions_are_exactly_middle_pairs n i j (by omega) (by omega)
        (by omega) hne).mpr ⟨h1, h2, h3, h4⟩⟩

/-- An inherited obstructed pair exists exactly when `3 ≤ n`. This is a fact about the
chain. Restated: the source `Fires S` takes a strategy that it never reads. -/
theorem inherited_obstruction_iff (n : Nat) :
    (∃ i j, BaseObstructed n i j) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨i, j, h⟩
    obtain ⟨hne, h1, h2, h3, h4⟩ := (baseObstructed_iff n i j).mp h
    omega
  · intro hn
    exact ⟨1, 2, (baseObstructed_iff n 1 2).mpr
      ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

/-- The defect of all-index locality, which is the source definition. For radius
`d ≥ 2` a view that factors through the window at every index gives the points 1 and 2
one value, whatever the colouring, and at every chain length `3 ≤ n` these two points
are an inherited obstructed pair. So under the source definition no radius-`d ≥ 2` view
clears any chain length `3 ≤ n`, with no alphabet hypothesis involved. -/
theorem all_index_locality_collapses {β : Type} (v : Nat → β) (colour : Nat → Nat)
    (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n)
    (hloc : ∃ g : List Nat → β, ∀ i, v i = g (colourBall colour i d)) :
    BaseObstructed n 1 2 ∧ v 1 = v 2 := by
  obtain ⟨g, hg⟩ := hloc
  have hball : colourBall colour 1 d = colourBall colour 2 d := by
    unfold colourBall
    rw [ball_left_clipped 1 d (by omega), ball_left_clipped 2 d (by omega)]
  refine ⟨(baseObstructed_iff n 1 2).mpr
    ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  rw [hg 1, hg 2, hball]

/-- Below chain length 3 every strategy clears, because there is nothing to clear. -/
theorem clearsOn_of_lt_three {d : Nat} (S : LocalStrategy d) (n : Nat) (hn : n < 3) :
    ClearsOn S n := by
  intro i j hij
  have h3 := (inherited_obstruction_iff n).mp ⟨i, j, hij⟩
  omega

/-- An identity-grade view clears. The converse fails: `stagewise_classification`. -/
theorem identityGrade_implies_clears {d : Nat} {S : LocalStrategy d}
    (h : IdentityGrade S) : Clears S :=
  fun n i j hij => h n i j hij.left_mem hij.right_mem hij.distinct

/-- The capacity bound applied to one chain length of one strategy: if its colours on
`{0, ..., n}` are below `k` and `n` has reached the threshold, some inherited obstructed
pair gets one view value. -/
theorem strategy_capacity_collision {d : Nat} (S : LocalStrategy d) (k n : Nat)
    (hk : ∀ x, x ≤ n → S.colour n x < k)
    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :
    ∃ i j, BaseObstructed n i j ∧ S.view n i = S.view n j := by
  obtain ⟨i, j, hij, hi0, hi1, hj0, hj1, hv⟩ :=
    capacity_bound (S.colour n) (S.view n) k d n hk (S.locality n) (by omega)
  exact ⟨i, j, (baseObstructed_iff n i j).mpr
    ⟨hij, by omega, by omega, by omega, by omega⟩, hv⟩

/-- Cost form of the bound. Task: clear chain length `n`. Class: radius-`d` strategies.
Cost: the number `k` of colours used on `{0, ..., n}`. Clearing needs
`n < k ^ (2 * d + 1) + 2 * d + 2`. -/
theorem clearing_alphabet_lower_bound {d : Nat} (S : LocalStrategy d) (k n : Nat)
    (hk : ∀ x, x ≤ n → S.colour n x < k) (hclear : ClearsOn S n) :
    n < k ^ (2 * d + 1) + 2 * d + 2 := by
  rcases Nat.lt_or_ge n (k ^ (2 * d + 1) + 2 * d + 2) with h | h
  · omega
  · obtain ⟨i, j, hob, hv⟩ := strategy_capacity_collision S k n hk (by omega)
    exact absurd hv (hclear i j hob)

/-- No radius-`d` strategy with a finite declaration clears at every chain length. -/
theorem finite_local_not_clears {d : Nat} (S : LocalStrategy d) (k : Nat)
    (hfinite : FiniteDeclaration k S) : ¬ Clears S := by
  intro hclears
  have hlt := clearing_alphabet_lower_bound S k (k ^ (2 * d + 1) + 2 * d + 2)
    (fun x hx => by
      have hc := hfinite (k ^ (2 * d + 1) + 2 * d + 2) x hx
      omega)
    (hclears _)
  omega

/-- Class-relative exclusion. For a radius-`d` strategy with a finite declaration over
`k` colours: it fails to clear at every chain length from the threshold on, so it does
not clear and is not identity-grade. The statement is about members of this class only.
Restated: the source conjuncts `Fires S` and the one mentioning `RecurringImport` are
not carried. -/
theorem g1_class_exclusion {d : Nat} (S : LocalStrategy d) (k : Nat)
    (hfinite : FiniteDeclaration k S) :
    (∀ n, k ^ (2 * d + 1) + 2 * d + 2 ≤ n → ¬ ClearsOn S n) ∧
      ¬ Clears S ∧ ¬ IdentityGrade S := by
  have hnot := finite_local_not_clears S k hfinite
  refine ⟨?_, hnot, fun hid => hnot (identityGrade_implies_clears hid)⟩
  intro n hn hclear
  have hlt := clearing_alphabet_lower_bound S k n
    (fun x hx => by
      have hc := hfinite n x hx
      omega)
    hclear
  omega

/-! ## 7. The five named strategies and a radius-two member -/

/-- `false ↦ 0`, `true ↦ 1`. -/
def boolCode : Bool → Nat
  | false => 0
  | true => 1

/-- Code of a depth-one profile in `{0, ..., 7}`. -/
def profileCode (p : Bool × Bool × Bool) : Nat :=
  boolCode p.1 + 2 * boolCode p.2.1 + 4 * boolCode p.2.2

/-- The structural colouring: the code of the depth-one profile on `reflState n`. -/
def structuralColour (n i : Nat) : Nat :=
  profileCode (profile1 (reflState n) i)

/-- The structural colouring uses colours below 8. -/
theorem structuralColour_lt_eight (n i : Nat) : structuralColour n i < 8 := by
  unfold structuralColour profileCode
  rcases profile1 (reflState n) i with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- A radius-0 strategy whose view is its colouring. -/
def zeroRadius (f : Nat → Nat → Nat) : LocalStrategy 0 where
  colour := f
  view := f
  locality := fun _ => ⟨fun xs => xs.headD 0, fun _ _ _ => rfl⟩

/-- No added view: the inherited depth-one profile is the whole view. -/
def bare : LocalStrategy 0 := zeroRadius structuralColour

/-- The inherited profile together with an explicit presence bit, the tag membership
that `profile1` already reads. Restated: the source defines `presence` as `bare`. -/
def presence : LocalStrategy 0 :=
  zeroRadius (fun n i =>
    structuralColour n i + 8 * boolCode (decide (i ∈ (reflState n).tags)))

/-- Radius-one structural observation: the code of the window of profile codes. -/
def depthTwo : LocalStrategy 1 where
  colour := structuralColour
  view := fun n i => encode 8 (colourBall (structuralColour n) i 1)
  locality := fun _ => ⟨encode 8, fun _ _ _ => rfl⟩

/-- A fresh mark per stage: at chain length `n` the colouring `x % (n - 1)`, which uses
one more colour at each stage. Restated: the source `perPairFreshMark` has the colour
and view of `valued` and differs from it only in a label. -/
def stagewiseFreshMark : LocalStrategy 0 :=
  zeroRadius (fun n x => x % (n - 1))

/-- One value rule at every chain length and radius: the point code. -/
def valued (d : Nat) : LocalStrategy d where
  colour := fun _ x => x
  view := fun _ i => i
  locality := point_code_local d

/-- `bare` clears exactly the chain lengths with nothing to clear. -/
theorem bare_clearsOn_iff (n : Nat) : ClearsOn bare n ↔ n < 3 := by
  constructor
  · intro hclear
    rcases Nat.lt_or_ge n 3 with h | h
    · omega
    · obtain ⟨i, j, hij⟩ := (inherited_obstruction_iff n).mpr h
      exact absurd (congrArg profileCode hij.same_profile) (hclear i j hij)
  · intro hn
    exact clearsOn_of_lt_three bare n (by omega)

/-- The presence bit separates nothing new: `presence` identifies exactly the pairs
`bare` identifies. -/
theorem presence_same_kernel (n i j : Nat) :
    presence.view n i = presence.view n j ↔ bare.view n i = bare.view n j := by
  have hb : ∀ b : Bool, boolCode b ≤ 1 := by intro b; cases b <;> decide
  have hi := structuralColour_lt_eight n i
  have hj := structuralColour_lt_eight n j
  have h1 := hb (decide (i ∈ (reflState n).tags))
  have h2 := hb (decide (j ∈ (reflState n).tags))
  have h3 := hb (profile1 (reflState n) i).2.1
  have h4 := hb (profile1 (reflState n) i).2.2
  have h5 := hb (profile1 (reflState n) j).2.1
  have h6 := hb (profile1 (reflState n) j).2.2
  have ei : structuralColour n i =
      boolCode (decide (i ∈ (reflState n).tags)) +
        2 * boolCode (profile1 (reflState n) i).2.1 +
        4 * boolCode (profile1 (reflState n) i).2.2 := rfl
  have ej : structuralColour n j =
      boolCode (decide (j ∈ (reflState n).tags)) +
        2 * boolCode (profile1 (reflState n) j).2.1 +
        4 * boolCode (profile1 (reflState n) j).2.2 := rfl
  show structuralColour n i + 8 * boolCode (decide (i ∈ (reflState n).tags)) =
      structuralColour n j + 8 * boolCode (decide (j ∈ (reflState n).tags)) ↔
    structuralColour n i = structuralColour n j
  constructor
  · intro h
    omega
  · intro h
    omega

/-- `depthTwo` clears exactly the chain lengths `n ≤ 4`. At `n = 5` the deep pair
`2, 3` has equal radius-one profiles by Omega's `depth_d_outrun`. -/
theorem depthTwo_clearsOn_iff (n : Nat) : ClearsOn depthTwo n ↔ n ≤ 4 := by
  have h3 : ∀ i, i < 3 → ∀ j, j < 3 → (1 ≤ i ∧ 1 ≤ j ∧ i ≠ j) →
      depthTwo.view 3 i ≠ depthTwo.view 3 j := by
    decide
  have h4 : ∀ i, i < 4 → ∀ j, j < 4 → (1 ≤ i ∧ 1 ≤ j ∧ i ≠ j) →
      depthTwo.view 4 i ≠ depthTwo.view 4 j := by
    decide
  constructor
  · intro hclear
    rcases Nat.lt_or_ge n 5 with h | h
    · omega
    · exfalso
      have hob : BaseObstructed n 2 3 :=
        (baseObstructed_iff n 2 3).mpr ⟨by omega, by omega, by omega, by omega, by omega⟩
      have hmap : ∀ i, colourBall (structuralColour n) i 1 =
          (profileD n i 1).map profileCode := by
        intro i
        unfold colourBall profileD
        rw [List.map_map]
        rfl
      have hball : colourBall (structuralColour n) 2 1 =
          colourBall (structuralColour n) 3 1 := by
        rw [hmap 2, hmap 3,
          depth_d_outrun n 2 3 1 (by omega) (by omega) (by omega) (by omega)]
      exact hclear 2 3 hob (congrArg (encode 8) hball)
  · intro hn
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · exact clearsOn_of_lt_three depthTwo n hlt
    · intro i j hij
      obtain ⟨hne, hi0, hi1, hj0, hj1⟩ := (baseObstructed_iff n i j).mp hij
      have hcases : n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl
      · exact h3 i hi1 j hj1 ⟨hi0, hj0, hne⟩
      · exact h4 i hi1 j hj1 ⟨hi0, hj0, hne⟩

/-- `bare` is in the finite class with 8 colours, is not identity-grade (by the class
exclusion applied to it), and clears exactly below chain length 3. -/
theorem bare_classification :
    FiniteDeclaration 8 bare ∧ ¬ IdentityGrade bare ∧ ∀ n, ClearsOn bare n ↔ n < 3 := by
  have hcol : ∀ n x, bare.colour n x < 8 := structuralColour_lt_eight
  refine ⟨fun n x _ => ?_,
    (g1_class_exclusion bare 8 (fun n x _ => hcol n x)).2.2, bare_clearsOn_iff⟩
  have h := hcol n x
  omega

/-- `presence` is in the finite class with 16 colours, is not identity-grade, and
clears exactly below chain length 3, as `bare` does. -/
theorem presence_classification :
    FiniteDeclaration 16 presence ∧ ¬ IdentityGrade presence ∧
      ∀ n, ClearsOn presence n ↔ n < 3 := by
  have hfin : FiniteDeclaration 16 presence := by
    intro n x _
    have hc := structuralColour_lt_eight n x
    have hb : boolCode (decide (x ∈ (reflState n).tags)) ≤ 1 := by
      cases decide (x ∈ (reflState n).tags) <;> decide
    show structuralColour n x + 8 * boolCode (decide (x ∈ (reflState n).tags)) < 16
    omega
  refine ⟨hfin, (g1_class_exclusion presence 16 hfin).2.2, ?_⟩
  intro n
  rw [← bare_clearsOn_iff n]
  constructor
  · intro h i j hij hv
    exact h i j hij ((presence_same_kernel n i j).mpr hv)
  · intro h i j hij hv
    exact h i j hij ((presence_same_kernel n i j).mp hv)

/-- `depthTwo` is in the finite class with 8 colours, is not identity-grade, and
clears exactly the chain lengths `n ≤ 4`. -/
theorem depthTwo_classification :
    FiniteDeclaration 8 depthTwo ∧ ¬ IdentityGrade depthTwo ∧
      ∀ n, ClearsOn depthTwo n ↔ n ≤ 4 := by
  have hcol : ∀ n x, depthTwo.colour n x < 8 := structuralColour_lt_eight
  refine ⟨fun n x _ => ?_,
    (g1_class_exclusion depthTwo 8 (fun n x _ => hcol n x)).2.2, depthTwo_clearsOn_iff⟩
  have h := hcol n x
  omega

/-- `stagewiseFreshMark` clears at every chain length; its colours at stage `n ≥ 2`
are below `n - 1`; it is not identity-grade (the points `0` and `1` get one value at
`n = 2`); and it has no finite declaration. So clearing does not need identity grade,
and a bound for each stage separately is not a finite declaration. -/
theorem stagewise_classification :
    Clears stagewiseFreshMark ∧
      (∀ n x, 2 ≤ n → stagewiseFreshMark.colour n x < n - 1) ∧
      ¬ IdentityGrade stagewiseFreshMark ∧
      ∀ k, ¬ FiniteDeclaration k stagewiseFreshMark := by
  have hclears : Clears stagewiseFreshMark := by
    intro n i j hij hv
    obtain ⟨hne, h1, h2, h3, h4⟩ := (baseObstructed_iff n i j).mp hij
    exact hne (mod_separates (n - 1) i j h1 (by omega) h3 (by omega) hv)
  refine ⟨hclears, ?_, ?_, ?_⟩
  · intro n x hn
    have h : stagewiseFreshMark.colour n x < n - 1 := Nat.mod_lt x (by omega)
    omega
  · intro hid
    exact hid 2 0 1 (by decide) (by decide) (by decide) (by decide)
  · intro k hfin
    exact finite_local_not_clears stagewiseFreshMark k hfin hclears

/-- At every radius `valued d` is identity-grade, hence clears, and has no finite
declaration. So the finite declaration in `g1_class_exclusion` is needed at every
radius. -/
theorem valued_classification (d : Nat) :
    IdentityGrade (valued d) ∧ Clears (valued d) ∧
      ∀ k, ¬ FiniteDeclaration k (valued d) := by
  have hid : IdentityGrade (valued d) := fun _ _ _ _ _ hne => hne
  exact ⟨hid, identityGrade_implies_clears hid,
    fun k h => Nat.lt_irrefl k (h k k (Nat.le_refl k))⟩

/-- The minimum alphabet at radius 0. Task: clear chain length `n`. Class: radius-0
strategies with a finite declaration. Cost: the number `k ≥ 1` of colours. Some member
with `k` colours clears chain length `n` exactly when `n < k + 2`; for `n ≥ 2` the
least such `k` is `n - 1`, the count `stagewiseFreshMark` uses at stage `n`. -/
theorem radius_zero_minimum_alphabet (n k : Nat) (hk : 0 < k) :
    (∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 2 := by
  have hpow : k ^ (2 * 0 + 1) = k := Nat.pow_one k
  constructor
  · rintro ⟨S, hfin, hclear⟩
    have h := clearing_alphabet_lower_bound S k n (hfin n) hclear
    omega
  · intro hn
    refine ⟨zeroRadius (fun _ x => x % k), fun _ x _ => Nat.mod_lt x hk, ?_⟩
    intro i j hij hv
    obtain ⟨hne, h1, h2, h3, h4⟩ := (baseObstructed_iff n i j).mp hij
    exact hne (mod_separates k i j h1 (by omega) h3 (by omega) hv)

/-- A two-colour word on the positions `1, ..., 36`, kept as the binary digits of one
numeral: `0 0 0 0 0 1 1 1 1 1 0 1 1 1 0 0 1 1 0 1 0 1 1 0 0 0 1 0 1 0 0 1 0 0 0 0`.
Its 32 windows of length 5 are the 32 binary words of length 5. Every other position
has colour 0. -/
def radiusTwoColour (x : Nat) : Nat := (4980111296 / 2 ^ x) % 2

/-- For each window code below 32, the position at which that window is centred. -/
def radiusTwoCentre (c : Nat) : Nat :=
  [3, 34, 33, 24, 32, 29, 23, 14, 26, 31, 28, 19, 17, 22, 13, 9, 4, 25, 30, 15, 27, 20,
    18, 10, 5, 16, 21, 11, 6, 12, 7, 8].getD c 0

/-- A radius-two member with two colours: the colouring `radiusTwoColour` at every chain
length; the view is the window code on the deep interior and the value `32 + i`, which
no window code takes, at the other points. -/
def radiusTwoMember : LocalStrategy 2 where
  colour := fun _ => radiusTwoColour
  view := fun n i =>
    if 2 < i ∧ i + 2 < n then encode 2 (colourBall radiusTwoColour i 2) else 32 + i
  locality := fun _ => ⟨encode 2, fun _ h1 h2 => if_pos ⟨h1, h2⟩⟩

/-- `radiusTwoMember` is in the finite class with 2 colours, is not identity-grade, and
clears exactly the chain lengths below `2 ^ 5 + 6 = 38`, the threshold of the bound at
`k = 2`, `d = 2`. At these parameters the bound is attained by a member whose colouring
and view are not constant. The 32 deep windows at chain length 37 are told apart by the
table `radiusTwoCentre`, checked by evaluation. -/
theorem radiusTwo_classification :
    FiniteDeclaration 2 radiusTwoMember ∧ ¬ IdentityGrade radiusTwoMember ∧
      ∀ n, ClearsOn radiusTwoMember n ↔ n < 2 ^ (2 * 2 + 1) + 2 * 2 + 2 := by
  have hcol : ∀ x, radiusTwoColour x < 2 := fun x => Nat.mod_lt _ (by decide)
  have hfin : FiniteDeclaration 2 radiusTwoMember := fun _ x _ => hcol x
  have hcentre : ∀ t, t < 32 →
      radiusTwoCentre (encode 2 (colourBall radiusTwoColour (t + 3) 2)) = t + 3 := by
    decide
  have h32 : 2 ^ (2 * 2 + 1) = 32 := by decide
  have hcode : ∀ i, encode 2 (colourBall radiusTwoColour i 2) < 32 := by
    intro i
    have hlt := encode_lt 2 (colourBall radiusTwoColour i 2) (fun z hz => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
      exact hcol x)
    rw [colourBall_length, h32] at hlt
    exact hlt
  refine ⟨hfin, (g1_class_exclusion radiusTwoMember 2 hfin).2.2, ?_⟩
  intro n
  constructor
  · intro hclear
    have h := clearing_alphabet_lower_bound radiusTwoMember 2 n (hfin n) hclear
    omega
  · intro hn i j hij hv
    obtain ⟨hne, hi0, hi1, hj0, hj1⟩ := (baseObstructed_iff n i j).mp hij
    have hview : ∀ x,
        (2 < x ∧ x + 2 < n ∧
            radiusTwoMember.view n x = encode 2 (colourBall radiusTwoColour x 2)) ∨
          ((x ≤ 2 ∨ n ≤ x + 2) ∧ radiusTwoMember.view n x = 32 + x) := by
      intro x
      rcases Nat.lt_or_ge 2 x with h1 | h1
      · rcases Nat.lt_or_ge (x + 2) n with h2 | h2
        · exact Or.inl ⟨h1, h2, if_pos ⟨h1, h2⟩⟩
        · exact Or.inr ⟨Or.inr h2,
            if_neg (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.2 h2))⟩
      · exact Or.inr ⟨Or.inl h1,
          if_neg (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.1 h1))⟩
    have hci := hcode i
    have hcj := hcode j
    rcases hview i with ⟨hi2, hi3, hvi⟩ | ⟨hi2, hvi⟩ <;>
      rcases hview j with ⟨hj2, hj3, hvj⟩ | ⟨hj2, hvj⟩ <;>
        rw [hvi, hvj] at hv
    · have hi' := hcentre (i - 3) (by omega)
      have hj' := hcentre (j - 3) (by omega)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ i)] at hi'
      rw [Nat.sub_add_cancel (by omega : 3 ≤ j)] at hj'
      rw [hv] at hi'
      omega
    · omega
    · omega
    · omega

/-- The class is not empty and its members are not all failures. Every radius and every
`k ≥ 1` has a member; the member given for that conjunct has a constant colouring and a
constant view. Members with a view that is not constant and that clear a chain length
with an inherited obstruction are given at three radii only: radius 0
(`radius_zero_minimum_alphabet`), radius 1 (`depthTwo` at chain length 4) and radius 2
(`radiusTwoMember` at chain length 37). For radius `d ≥ 3` no such member is exhibited.
At every radius some strategy outside the class clears. -/
theorem class_nonvacuity :
    (∀ d k, 0 < k → ∃ S : LocalStrategy d, FiniteDeclaration k S) ∧
      (∃ S : LocalStrategy 1, FiniteDeclaration 8 S ∧ ClearsOn S 4 ∧
        ∃ i j, BaseObstructed 4 i j) ∧
      (∃ S : LocalStrategy 2, FiniteDeclaration 2 S ∧ ClearsOn S 37 ∧
        ∃ i j, BaseObstructed 37 i j) ∧
      (∀ d, ∃ S : LocalStrategy d, Clears S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d k hk
    exact ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ => ⟨fun _ => 0, fun _ _ _ => rfl⟩⟩,
      fun _ _ _ => hk⟩
  · exact ⟨depthTwo, depthTwo_classification.1,
      (depthTwo_clearsOn_iff 4).mpr (Nat.le_refl 4),
      (inherited_obstruction_iff 4).mpr (by decide)⟩
  · exact ⟨radiusTwoMember, radiusTwo_classification.1,
      (radiusTwo_classification.2.2 37).mpr (by decide),
      (inherited_obstruction_iff 37).mpr (by decide)⟩
  · intro d
    exact ⟨valued d, (valued_classification d).2.1⟩

/-- Clearing does not remove the inherited obstruction. Some strategy clears, and at
every chain length `3 ≤ n` a pair that its view separates is still an inherited
obstructed pair: `BaseObstructed` reads the chain, not the strategy. A statement tying
clearing to the absence of later obstructions would need a state-transition hypothesis
that this class does not have. -/
theorem clears_does_not_imply_not_fires :
    ∃ S : LocalStrategy 0, Clears S ∧
      ∀ n, 3 ≤ n → ∃ i j, BaseObstructed n i j ∧ S.view n i ≠ S.view n j := by
  refine ⟨valued 0, (valued_classification 0).2.1, ?_⟩
  intro n hn
  obtain ⟨i, j, hij⟩ := (inherited_obstruction_iff n).mpr hn
  exact ⟨i, j, hij, (valued_classification 0).2.1 n i j hij⟩

/-! ## 8. The `2 ^ w` signature bound -/

/-- The `w` low binary digits of `x`, lowest first. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: bits w (x / 2)

/-- `bits w x` has width `w`. -/
theorem bits_length : ∀ w x, (bits w x).length = w
  | 0, _ => rfl
  | w + 1, x => by
      show (bits w (x / 2)).length + 1 = w + 1
      rw [bits_length w (x / 2)]

/-- Below `2 ^ w` the digit list determines the number. -/
theorem bits_inj : ∀ w x y, x < 2 ^ w → y < 2 ^ w → bits w x = bits w y → x = y
  | 0, x, y, hx, hy, _ => by
      have h1 : (2 : Nat) ^ 0 = 1 := rfl
      omega
  | w + 1, x, y, hx, hy, h => by
      have hpow : (2 : Nat) ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
      have hcons : decide (x % 2 = 1) :: bits w (x / 2) =
          decide (y % 2 = 1) :: bits w (y / 2) := h
      have hhead : decide (x % 2 = 1) = decide (y % 2 = 1) := (List.cons.inj hcons).1
      have htail : bits w (x / 2) = bits w (y / 2) := (List.cons.inj hcons).2
      have hrec : x / 2 = y / 2 :=
        bits_inj w (x / 2) (y / 2) (by omega) (by omega) htail
      have hbit : x % 2 = y % 2 := by
        by_cases hx1 : x % 2 = 1
        · have hd : decide (y % 2 = 1) = true := by
            rw [← hhead]; exact decide_eq_true hx1
          have hy1 : y % 2 = 1 := of_decide_eq_true hd
          omega
        · have hd : decide (y % 2 = 1) = false := by
            rw [← hhead]; exact decide_eq_false hx1
          have hy1 : ¬ y % 2 = 1 := of_decide_eq_false hd
          omega
      omega

/-- The signature bound. If each of the indices below `n` carries a signature of `w`
Boolean entries and `2 ^ w < n`, two indices `p < q < n` carry the same signature; any
reader that is a function of the signature gives them one value. A corollary of
`collision_of_lt` through the base-2 code. Restated: the source records this as a
Python computation at widths 1 to 3 with the Lean obligation OPEN. -/
theorem signature_capacity (w n : Nat) (sig : Nat → List Bool)
    (hlen : ∀ x, x < n → (sig x).length = w) (hn : 2 ^ w < n) :
    ∃ p q, p < q ∧ q < n ∧ sig p = sig q := by
  have hbd : ∀ l : List Bool, ∀ z ∈ l.map boolCode, z < 2 := by
    intro l z hz
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    cases b <;> decide
  have hmapinj : ∀ l m : List Bool, l.map boolCode = m.map boolCode → l = m := by
    intro l
    induction l with
    | nil =>
        intro m h
        cases m with
        | nil => rfl
        | cons b t => exact absurd h (by simp)
    | cons a s ih =>
        intro m h
        cases m with
        | nil => exact absurd h (by simp)
        | cons b t =>
            have h' : boolCode a :: s.map boolCode = boolCode b :: t.map boolCode := h
            have hab : a = b := by
              have hc := (List.cons.inj h').1
              cases a <;> cases b <;> first | rfl | exact absurd hc (by decide)
            rw [hab, ih t (List.cons.inj h').2]
  have hcode : ∀ x, x < n → encode 2 ((sig x).map boolCode) < 2 ^ w := by
    intro x hx
    have hlt := encode_lt 2 ((sig x).map boolCode) (hbd (sig x))
    rw [List.length_map, hlen x hx] at hlt
    exact hlt
  obtain ⟨p, q, hpq, hq, heq⟩ :=
    collision_of_lt n (2 ^ w) (fun x => encode 2 ((sig x).map boolCode)) hcode (by omega)
  refine ⟨p, q, hpq, hq, hmapinj _ _ (encode_inj 2 _ _ ?_ (hbd _) (hbd _) heq)⟩
  rw [List.length_map, List.length_map, hlen p (by omega), hlen q hq]

/-- `2 ^ w` is the exact threshold: a collision is forced for every family of width-`w`
signatures on `n` indices exactly when `2 ^ w < n`. At `n ≤ 2 ^ w` the binary digits
`bits w` are pairwise distinct. -/
theorem signature_capacity_exact (w n : Nat) :
    (∀ sig : Nat → List Bool, (∀ x, x < n → (sig x).length = w) →
        ∃ p q, p < q ∧ q < n ∧ sig p = sig q) ↔ 2 ^ w < n := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (2 ^ w) n with hlt | hge
    · omega
    · obtain ⟨p, q, hpq, hq, heq⟩ := h (bits w) (fun x _ => bits_length w x)
      have hpq' := bits_inj w p q (by omega) (by omega) heq
      omega
  · intro hn sig hlen
    exact signature_capacity w n sig hlen (by omega)

end OmegaCodex.LocalStrategyCapacity
