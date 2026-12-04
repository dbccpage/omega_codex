/-
  WGOC packet — Setting NG: the bare-difference no-go.

  Packet: WGOC-20260730. Frozen statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  This module is the packet's honesty gate. Settings W1–W6 show that a
  DECLARED probe family plus a context structure generates a unique minimal
  observer. NG shows the declaration is not decoration: with a BARE inequality
  `a ≠ b` and nothing else, two incomparable maximal solutions exist and NO
  greatest quotient over the carrier is selected — on a carrier of at least
  three states. `Fin2Boundary` records where that fails (|X| = 2), and `NGg`
  records what actually does the selecting (the total probe assignment, NOT
  the outcome type).

  Contents (frozen labels):
    NGa0 `core_trivial`                  — under the trivial action Core is the
                                           identity operation, so nothing in NG
                                           is an artifact of context closure.
    NGa  `sep_E1`, `sep_E2`              — both candidates solve the bare
                                           constraint.
    NGb  `E1_maximal`, `E2_maximal`      — each is maximal (nothing strictly
                                           coarser still separates a from b).
    NGc  `not_sub_E1_E2`, `not_sub_E2_E1`,
         `E1_ne_E2`                      — they are incomparable and distinct.
    NGd  `no_greatest_separator`         — THE NO-GO: no greatest solution
                                           exists.
    NGe  `E1_two_classes`, `E2_two_classes`
                                         — both are two-state quotients
                                           (abstractly isomorphic, yet neither
                                           refines the other).
    NGf  `typed_probe_restores_canonical`
                                         — with a DECLARED probe on the same
                                           carrier, the greatest solution
                                           exists and is E1.

  Added in round 2 (operator review):
    NGg  `outcome_type_does_not_select`  — pi1 and pi2 have the SAME outcome
                                           type and separate the SAME pair,
                                           yet give incomparable observers. So
                                           the outcome type selects nothing;
                                           the TOTAL ASSIGNMENT does.
         `unnamed_state_placement_selects`
                                         — the precise locus: both separate
                                           (0,1); they differ in where the
                                           unconstrained state 2 is placed.
    Fin2Boundary `exists_greatest_on_two`
                                         — the no-go is NOT universal: on a
                                           two-element carrier a greatest
                                           solution exists.

  Boxed conclusions, RESTATED IN ROUND 2 (operator review):
    "A bare separation constraint need NOT determine a greatest observer"
      — for |X| ≥ 3 (NGd). On Fin 2 a greatest solution EXISTS
        (`Fin2Boundary.exists_greatest_on_two`), so this is not universal.
    "A declared TOTAL PROBE FAMILY together with its context action
     determines a minimal observer relative to those data"
      (W1c/W1d/W1e). NOT "typing restores canonicity": `NGg` shows two
      probes with the SAME outcome type separating the SAME pair whose
      observers are incomparable, so the outcome type selects nothing.

  AuthorityEffect: None. A no-go is a refusal, not a license: it forbids a
  construction, it does not authorize one.
-/
import «004_wgoc_convergence»

namespace WGOC

namespace NoGo

open PCC

/-- The trivial one-context action on the 3-state carrier. Contexts are
present in the setting but do nothing, so every phenomenon below is caused by
the bareness of the witness — never by a poverty of contexts. -/
def trivM : MAction Unit (Fin 3) where
  one := ()
  mul := fun _ _ => ()
  one_mul := fun c => by cases c; rfl
  mul_one := fun c => by cases c; rfl
  mul_assoc := fun _ _ _ => rfl
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-- **NGa0.** Under the trivial action the contextual core is the identity
operation on relations. So NG is a statement about bare difference, not an
artifact of a degenerate closure operator. -/
theorem core_trivial (R : Fin 3 → Fin 3 → Prop) : RelEq (core trivM R) R :=
  fun _ _ => ⟨fun h => h (), fun h _ => h⟩

/-- Indicator of `{1}` — classes `{0, 2} | {1}`. -/
def pi1 : Fin 3 → Bool := fun x => decide (x.val = 1)

/-- Indicator of `{0}` — classes `{0} | {1, 2}`. -/
def pi2 : Fin 3 → Bool := fun x => decide (x.val = 0)

/-- First candidate observer: `{a, c} | {b}`. -/
def E1 : Fin 3 → Fin 3 → Prop := kerF pi1

/-- Second candidate observer: `{a} | {b, c}`. -/
def E2 : Fin 3 → Fin 3 → Prop := kerF pi2

instance : DecidableRel E1 :=
  fun a b => inferInstanceAs (Decidable (pi1 a = pi1 b))

instance : DecidableRel E2 :=
  fun a b => inferInstanceAs (Decidable (pi2 a = pi2 b))

/-- The BARE witness: an equivalence that merely refuses to relate `a` and
`b`. No probe, no outcome type, no orientation — exactly the operator brief's
"only the witness `a ≠ b`". -/
def Sep (E : Fin 3 → Fin 3 → Prop) : Prop :=
  Equivalence E ∧ ¬ E 0 1

/-- **NGa.** Both candidates satisfy the bare constraint. -/
theorem sep_E1 : Sep E1 := ⟨kerF_equivalence pi1, by decide⟩

theorem sep_E2 : Sep E2 := ⟨kerF_equivalence pi2, by decide⟩

/-- **NGb.** `E1` is maximal: any solution containing it equals it. (The
missing pair would have to relate the two `E1`-classes, and transitivity then
forces `a ~ b`.) -/
theorem E1_maximal (F : Fin 3 → Fin 3 → Prop) (hF : Sep F) (hsub : Sub E1 F) :
    RelEq F E1 := by
  intro x y
  refine ⟨fun hxy => ?_, fun hxy => hsub x y hxy⟩
  -- if F related two distinct E1-classes it would relate 0 and 1
  have h02 : F 0 2 := hsub 0 2 (by decide)
  have h20 : F 2 0 := hF.1.symm h02
  revert hxy
  -- decide the E1-membership of the pair, then discharge the F-side
  match x, y with
  | 0, 0 => exact fun _ => by decide
  | 0, 1 => exact fun h => absurd h hF.2
  | 0, 2 => exact fun _ => by decide
  | 1, 0 => exact fun h => absurd (hF.1.symm h) hF.2
  | 1, 1 => exact fun _ => by decide
  | 1, 2 => exact fun h => absurd (hF.1.symm (hF.1.trans h h20)) hF.2
  | 2, 0 => exact fun _ => by decide
  | 2, 1 => exact fun h => absurd (hF.1.trans h02 h) hF.2
  | 2, 2 => exact fun _ => by decide

/-- **NGb.** `E2` is maximal, by the mirror-image argument. -/
theorem E2_maximal (F : Fin 3 → Fin 3 → Prop) (hF : Sep F) (hsub : Sub E2 F) :
    RelEq F E2 := by
  intro x y
  refine ⟨fun hxy => ?_, fun hxy => hsub x y hxy⟩
  have h12 : F 1 2 := hsub 1 2 (by decide)
  have h21 : F 2 1 := hF.1.symm h12
  revert hxy
  match x, y with
  | 0, 0 => exact fun _ => by decide
  | 0, 1 => exact fun h => absurd h hF.2
  | 0, 2 => exact fun h => absurd (hF.1.trans h h21) hF.2
  | 1, 0 => exact fun h => absurd (hF.1.symm h) hF.2
  | 1, 1 => exact fun _ => by decide
  | 1, 2 => exact fun _ => by decide
  | 2, 0 => exact fun h => absurd (hF.1.symm (hF.1.trans h12 h)) hF.2
  | 2, 1 => exact fun _ => by decide
  | 2, 2 => exact fun _ => by decide

/-- **NGc.** Neither candidate refines the other. -/
theorem not_sub_E1_E2 : ¬ Sub E1 E2 := by
  intro h
  exact absurd (h 0 2 (by decide)) (by decide)

theorem not_sub_E2_E1 : ¬ Sub E2 E1 := by
  intro h
  exact absurd (h 1 2 (by decide)) (by decide)

theorem E1_ne_E2 : ¬ RelEq E1 E2 := by
  intro h
  exact not_sub_E1_E2 (fun x y hxy => (h x y).mp hxy)

/-- **NGd — THE NO-GO.** There is no greatest solution of the bare constraint:
a relation containing both `E1` and `E2` would relate `a ~ c` and `c ~ b`, and
transitivity would then force `a ~ b`, which the constraint forbids.

Therefore **a bare separation constraint is INSUFFICIENT** to determine a
greatest observer — ON THIS CARRIER, and more generally for `|X| ≥ 3`. It is
NOT a universal law: `Fin2Boundary.exists_greatest_on_two` shows a greatest
solution DOES exist on a two-element carrier (round-2 correction; the round-1
docstring omitted this scope).

NGf shows that on this carrier one declared probe suffices to restore a
greatest solution — but see `NGg`: it is the probe's TOTAL ASSIGNMENT that
does so, not the fact that it has an outcome type. That typing, an
orientation, or any specific alternative is NECESSARY in general is **not**
mechanized here, and is not claimed. -/
theorem no_greatest_separator :
    ¬ ∃ G : Fin 3 → Fin 3 → Prop, Sep G ∧ ∀ F, Sep F → Sub F G := by
  intro h
  match h with
  | ⟨G, hG, hmax⟩ =>
    have h1 : Sub E1 G := hmax E1 sep_E1
    have h2 : Sub E2 G := hmax E2 sep_E2
    have hac : G 0 2 := h1 0 2 (by decide)
    have hcb : G 2 1 := h2 2 1 (by decide)
    exact hG.2 (hG.1.trans hac hcb)

/-- **NGe.** Both maximal solutions are two-state quotients: they are
abstractly isomorphic as observers, which is precisely why no canonical choice
over the carrier `X` is available — the tie cannot be broken by counting. -/
theorem E1_two_classes : (reps E1 Chain3.xs).length = 2 := by decide

theorem E2_two_classes : (reps E2 Chain3.xs).length = 2 := by decide

/-- **NGf — the contrast.** Admit the single probe `pi1` (outcome type `Bool`)
on the very same carrier and trivial action. Now the greatest
difference-preserving equivalence EXISTS and is `E1`.

READ THE CONTRAST PRECISELY (corrected in round 2). What restores a greatest
solution is **declaring a total probe function**, NOT the fact that the probe
has an outcome type. `NGg.outcome_type_does_not_select` below proves this: the
sibling probe `pi2` has the SAME outcome type `Bool` and separates the SAME
named pair `(0, 1)`, yet its greatest solution is `E2`, which is incomparable
with `E1`. So "typing" in the sense of *having* an outcome type selects
nothing; the observer is determined by the whole assignment `x ↦ pi x`.

The probe family is `fun (_ : Unit) => pi1`, i.e. exactly one admitted probe;
`bI` at that family is `E1` pointwise. -/
def typedFamily : Unit → Fin 3 → Bool := fun _ => pi1

theorem typed_bI_eq_E1 : RelEq (bI trivM typedFamily) E1 :=
  fun _ _ => ⟨fun h => h () (), fun h _ _ => h⟩

theorem typed_probe_restores_canonical :
    PreservesDifferences trivM typedFamily E1 ∧
      (∀ F, PreservesDifferences trivM typedFamily F → Sub F E1) := by
  refine ⟨fun x y _ _ hxy => hxy, fun F hF x y hxy => ?_⟩
  exact (typed_bI_eq_E1 x y).mp (preserves_sub_bI trivM typedFamily hF x y hxy)


/-- The typed observer separates exactly the pair the bare witness named, and
`E2` is NOT a solution of the typed problem — the ambiguity is gone. -/
theorem typed_excludes_E2 : ¬ PreservesDifferences trivM typedFamily E2 := by
  intro h
  have := h 1 2 () () (by decide)
  exact absurd this (by decide)

/-- **NGf (the contrast, packaged).** `typed_probe_restores_canonical` above
is, after unfolding, `Sub E₁ E₁ ∧ (Sub F E₁ → Sub F E₁)` — definitional, since
`PreservesDifferences … F` IS `Sub F E₁` here. Stating only that would be
vacuous, so the actual contrast with NGd is packaged here, and its three
non-definitional conjuncts are what carry it:

  1. `Sep E₁` — the greatest typed solution is ITSELF a solution of the bare
     problem, so the typed problem is a genuine refinement of it and not a
     different question;
  2. `¬ Sep-maximal E₂ is typed-preserving` — the OTHER maximal bare solution
     is excluded by the typing, so the typed problem breaks the NGd tie;
  3. `¬ ∃` greatest bare solution (NGd) — which is what makes 1 and 2 a
     contrast rather than a restatement.

The fourth conjunct (greatestness) is the definitional one and is labeled as
such. WHY the typed problem has a greatest solution at all: its solution set
is `{F : Sub F E₁}`, which is down-closed and closed under arbitrary unions of
relations; the bare problem's solution set is NOT closed under join, because
the join of two equivalences is its transitive closure — exactly the step that
manufactures `a ∼ b` in NGd's proof. -/
theorem typed_selects_E1_among_bare :
    Sep E1 ∧
      PreservesDifferences trivM typedFamily E1 ∧
      ¬ PreservesDifferences trivM typedFamily E2 ∧
      (∀ F, PreservesDifferences trivM typedFamily F → Sub F E1) ∧
      ¬ ∃ G : Fin 3 → Fin 3 → Prop, Sep G ∧ ∀ F, Sep F → Sub F G :=
  ⟨sep_E1,
   typed_probe_restores_canonical.1,
   typed_excludes_E2,
   typed_probe_restores_canonical.2,
   no_greatest_separator⟩

/-! ## NGg — what the typed probe actually contributes (round-2 correction)

Round-2 operator review established that the round-1 framing ("typing is
load-bearing", "typing restores canonicity") mislocated the cause. The
mechanized content below separates the two candidate causes and shows which
one does the work.
-/

namespace NGg

/-- The sibling probe family, built from `pi2` — SAME outcome type `Bool`,
and it separates the SAME named pair `(0, 1)`. -/
def typedFamily2 : Unit → Fin 3 → Bool := fun _ => pi2

theorem typed2_bI_eq_E2 : RelEq (bI trivM typedFamily2) E2 :=
  fun _ _ => ⟨fun h => h () (), fun h _ _ => h⟩

/-- The `pi2` problem has a greatest solution too — namely `E2`. -/
theorem typed2_restores_canonical :
    PreservesDifferences trivM typedFamily2 E2 ∧
      (∀ F, PreservesDifferences trivM typedFamily2 F → Sub F E2) := by
  refine ⟨fun x y _ _ hxy => hxy, fun F hF x y hxy => ?_⟩
  exact (typed2_bI_eq_E2 x y).mp
    (preserves_sub_bI trivM typedFamily2 hF x y hxy)

/-- …and it EXCLUDES `E1`, exactly mirroring how the `pi1` problem excludes
`E2`. The two typed problems are symmetric. -/
theorem typed2_excludes_E1 : ¬ PreservesDifferences trivM typedFamily2 E1 := by
  intro h
  have := h 0 2 () () (by decide)
  exact absurd this (by decide)

/-- **NGg — THE OUTCOME TYPE DOES NOT SELECT THE OBSERVER.**

Both admitted probes are `Fin 3 → Bool`: identical outcome type. Both separate
the same named pair `(0, 1)` — the pair the bare witness names. Yet the
greatest solutions they induce, `E1` and `E2`, are incomparable and distinct.

Therefore what breaks the NGd tie is NOT that the probe is "typed" (has an
outcome type), and NOT which pair it separates. It is the **total assignment**
`x ↦ p x` — the probe's value at EVERY state, including the states the bare
witness never mentions. Concretely (`unnamed_state_placement_selects` below):
both probes separate `0` from `1`, but `pi1` gives state `2` the same value as
state `0`, while `pi2` gives it the same value as state `1`. The constraint
`¬ E 0 1` says nothing whatever about state `2`; that free placement is the
entire difference between the two observers.

Corrected reading, replacing round 1's "typing restores canonicity":
  * a bare separation constraint need NOT determine a greatest observer
    (NGd — and see `Fin2Boundary` for where it does);
  * a DECLARED TOTAL PROBE FAMILY together with its context action determines
    a minimal observer relative to those data;
  * different total probe families with the same outcome type and the same
    separated pair determine DIFFERENT, incomparable observers. -/
theorem outcome_type_does_not_select :
    -- same outcome type: both families land in `Bool` (by their types), and
    -- both separate the pair the bare witness names …
    (pi1 0 ≠ pi1 1) ∧ (pi2 0 ≠ pi2 1) ∧
    -- … each induces a greatest solution of its own typed problem …
    RelEq (bI trivM typedFamily) E1 ∧ RelEq (bI trivM typedFamily2) E2 ∧
    -- … yet those two observers are incomparable and distinct.
    ¬ Sub E1 E2 ∧ ¬ Sub E2 E1 ∧ ¬ RelEq E1 E2 :=
  ⟨by decide, by decide,
   typed_bI_eq_E1, typed2_bI_eq_E2,
   not_sub_E1_E2, not_sub_E2_E1, E1_ne_E2⟩

/-- The precise locus of the difference. Both probes separate the named pair
`(0, 1)`. They differ in where each puts the state the constraint never
mentions: `pi1` groups `2` with `0`, `pi2` groups `2` with `1`. That free
placement — not the outcome type, not the separated pair — is what selects
the observer. -/
theorem unnamed_state_placement_selects :
    (pi1 0 ≠ pi1 1) ∧ (pi2 0 ≠ pi2 1) ∧
      (pi1 2 = pi1 0) ∧ (pi2 2 = pi2 1) := by
  decide

end NGg

/-! ## Fin2Boundary — the no-go is NOT universal (round-2 correction)

Round-2 operator review: on a two-element carrier the bare separation problem
DOES have a greatest solution, so NGd is a statement about carriers with at
least three states, not a universal law. Mechanized here so the boxed
conclusion cannot be read as unconditional.
-/

namespace Fin2Boundary

/-- The bare constraint on a two-element carrier. -/
def Sep2 (E : Fin 2 → Fin 2 → Prop) : Prop :=
  Equivalence E ∧ ¬ E 0 1

/-- The discrete relation on `Fin 2`. -/
def D2 : Fin 2 → Fin 2 → Prop := fun a b => a = b

theorem sep_D2 : Sep2 D2 :=
  ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, by
    show ¬ ((0 : Fin 2) = 1)
    decide⟩

/-- Every solution of the bare constraint on `Fin 2` is contained in `D2`:
with only two states, relating any distinct pair IS relating `0` and `1`. -/
theorem greatest_D2 (F : Fin 2 → Fin 2 → Prop) (hF : Sep2 F) : Sub F D2 := by
  intro x y hxy
  match x, y with
  | 0, 0 => rfl
  | 0, 1 => exact absurd hxy hF.2
  | 1, 0 => exact absurd (hF.1.symm hxy) hF.2
  | 1, 1 => rfl

/-- **Fin2 boundary.** On a two-element carrier a greatest solution of the
bare separation problem EXISTS. So NGd's "no greatest solution" is a fact
about `|X| ≥ 3`, not a universal law about bare difference. The census in the
round-2 annex records `(solutions, maximal, greatest)` as
`Fin2 = (1, 1, 1)`, `Fin3 = (3, 2, 0)`, `Fin4 = (10, 4, 0)`,
`Fin5 = (37, 8, 0)`, `Fin6 = (151, 16, 0)`. -/
theorem exists_greatest_on_two :
    ∃ G : Fin 2 → Fin 2 → Prop, Sep2 G ∧ ∀ F, Sep2 F → Sub F G :=
  ⟨D2, sep_D2, greatest_D2⟩

/-- The two-state solution set is a singleton up to pointwise equality: any
solution is exactly `D2`, since `D2 ⊆ F` holds by reflexivity. -/
theorem unique_solution_on_two (F : Fin 2 → Fin 2 → Prop) (hF : Sep2 F) :
    RelEq F D2 :=
  fun x y => ⟨fun h => greatest_D2 F hF x y h, fun h => by
    show F x y
    rw [show x = y from h]
    exact hF.1.refl y⟩

end Fin2Boundary

end NoGo

end WGOC
