import Aleph.«0.2.3.1.3.FiberDescent»

/-!
# Aleph.Discovery.SixPredicates

AuthorityEffect: None.

Piece 3 of the piece-by-piece expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction`, paper 110
(set-theoretic fiber descent), on top of pieces 1+2 (`FiberDescent`,
`FiberWidth`, merged as PR #1274).

Manuscript statement (110, fetched in full; "Six predicates that
stay six"): on `X = Bool × Bool`, `M = Bool`, `p (a, b) = a`,
`i (a) = (a, false)`, `P = i ∘ p`, the walk separates six leftover
predicates -- escape, descent failure, projected motion, composition
defect, literal invariance, observational zero -- with separating
models, and Theorems 1 and 2 explain the separation on the descent
side. The note does not recompute the tables; this module does.

Owner recovery (statement level, before writing):
- `Aleph.Discovery.FiberDescent` owns descent existence/uniqueness
  (110 Thm 1, corrected), `Refines`, sufficiency direction.
- `Aleph.Discovery.TransformationDescent` owns `Descends`/`Adequate`
  and projected dynamics under adequacy (`projected_comp`); it does
  not state the six predicates or their separation.
- The zero-relation quotient (`ZeroRel`, `classOf_eq_iff_zeroRel`,
  `ResidualQuotient`) is owned by the primitive-difference modules
  recorded in the campaign owner-recovery; Prop 3 below is stated
  for an arbitrary supplied `Setoid`, bridging by the quotient
  universal property, not duplicating that owner.
- No owner states escape / projected motion / composition defect /
  literal invariance / observational zero as predicates on a
  supplied section, nor the implication graph. That residue is
  built here.

Formalization choices, priced explicitly:
- A section `i` with `∀ m, p (i m) = m` is supplied data throughout
  §1--§3 (the manuscript's standing setup). Descent failure itself
  needs no section.
- Composition defect is the single-map form: the selected map of
  `T ∘ T` differs from the composite of the selected map of `T`
  with itself. The manuscript's family form `S_uv ≠ S_u ∘ S_v` is
  the same statement for the pair `(T, T)`; the general pair form
  is recorded in the ledger, not separately formalized.
- Observational zero is parameterized by a supplied zero relation
  `Z : X → X → Prop`: the escape residual at `m` is
  `(T (i m), P (T (i m)))`, and it is observationally zero when
  `Z` holds of that pair for every `m`. The manuscript's one
  recorded direction (total zero relation ⇒ observational zero
  despite literal difference) is `observationalZero_of_total`
  plus the toggle model; the converse is not claimed by the
  manuscript and is refuted here (`sep_observationalZero_literal`).
- The implication graph is decided over all supplied
  `(X, M, p, i, T, Z)` with `Z` reflexive where stated. Of the 30
  directed pairs, exactly three implications hold:
  composition defect ⇒ escape, composition defect ⇒ descent
  failure, literal invariance ⇒ observational zero. Every other
  directed pair is refuted by an explicit `Bool × Bool` model
  below (§4). Two further exact relations are negations, not
  implications: literal invariance is the negation of escape
  (pointwise, `literalInvariance_iff_not_escape` under
  `DecidableEq X`), and descent / literal invariance each force
  the composition defect to vanish.

Terms: carrier, report, section, map, and zero relation are
supplied. No analytic, quantum, or halting claim is made; the
four-machine reading of paper 130 is in `FiberWidth`, not here.
This module does not establish that the walk is closed (110 says
publishing the note does not close it), nor any statement of
papers 010--130 beyond the finite statements proved here.
-/

set_option autoImplicit false

namespace Aleph.Discovery.SixPredicates

open Aleph.Discovery.FiberDescent

universe u v

/-! ## 1. The six predicates on a supplied section -/

/-- The selected map of 110 Theorem 2: `S = p ∘ T ∘ i`. It always
exists when a section is supplied; whether it descends is the
content of `selectedMap_descends_iff`. -/
@[reducible] def selectedMap {X : Type u} {M : Type v} (p : X → M) (i : M → X)
    (T : X → X) : M → M :=
  fun m => p (T (i m))

/-- Escape: some selected point leaves the image of the section
under `T`, i.e. `T (i m)` differs from its projection
`P (T (i m)) = i (p (T (i m)))`. -/
@[reducible] def Escape {X : Type u} {M : Type v} (p : X → M) (i : M → X)
    (T : X → X) : Prop :=
  ∃ m, T (i m) ≠ i (p (T (i m)))

/-- Descent failure: no total descended map exists. Needs no
section; equivalent to failure of the fiber law
(`descentFailure_iff_not_fiber_law`). -/
@[reducible] def DescentFailure {X : Type u} {M : Type v} (p : X → M)
    (T : X → X) : Prop :=
  ¬ ∃ Tbar : M → M, ∀ x, Tbar (p x) = p (T x)

/-- Projected motion: the selected map is not the identity. -/
@[reducible] def ProjectedMotion {X : Type u} {M : Type v} (p : X → M)
    (i : M → X) (T : X → X) : Prop :=
  ∃ m, selectedMap p i T m ≠ m

/-- Composition defect (single-map form): the selected map of
`T ∘ T` differs from the composite of the selected map of `T`
with itself, at some report value. -/
@[reducible] def CompositionDefect {X : Type u} {M : Type v} (p : X → M)
    (i : M → X) (T : X → X) : Prop :=
  ∃ m, selectedMap p i (T ∘ T) m
    ≠ selectedMap p i T (selectedMap p i T m)

/-- Literal invariance: `T` stays on the image of the section at
every selected point, `T (i m) = P (T (i m))`. -/
@[reducible] def LiteralInvariance {X : Type u} {M : Type v} (p : X → M)
    (i : M → X) (T : X → X) : Prop :=
  ∀ m, T (i m) = i (p (T (i m)))

/-- Observational zero, parameterized by a supplied zero relation
`Z`: the escape residual `(T (i m), P (T (i m)))` is `Z`-zero at
every report value. With `Z = Eq` this is literal invariance
(`observationalZero_eq_iff_literalInvariance`); with `Z` total it
holds regardless of escape (`observationalZero_of_total`). -/
@[reducible] def ObservationalZero {X : Type u} {M : Type v} (p : X → M)
    (i : M → X) (T : X → X) (Z : X → X → Prop) : Prop :=
  ∀ m, Z (T (i m)) (i (p (T (i m))))

/-! ## 2. Exact relations: negations and the three implications -/

/-- Literal invariance excludes escape, constructively. -/
theorem not_escape_of_literalInvariance {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X}
    (h : LiteralInvariance p i T) : ¬ Escape p i T := by
  rintro ⟨m, hm⟩
  exact hm (h m)

/-- Escape excludes literal invariance, constructively. -/
theorem not_literalInvariance_of_escape {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X}
    (h : Escape p i T) : ¬ LiteralInvariance p i T := by
  intro hli
  exact not_escape_of_literalInvariance hli h

/-- Literal invariance is exactly the negation of escape, once
equality on the carrier is decidable. Without decidability only
the two constructive directions above hold; the manuscript's
"stay six" table lists both words, but they are one predicate and
its negation, not two independent axes. -/
theorem literalInvariance_iff_not_escape {X : Type u} {M : Type v}
    [DecidableEq X] {p : X → M} {i : M → X} {T : X → X} :
    LiteralInvariance p i T ↔ ¬ Escape p i T := by
  constructor
  · exact not_escape_of_literalInvariance
  · intro h m
    by_cases hm : T (i m) = i (p (T (i m)))
    · exact hm
    · exact absurd ⟨m, hm⟩ h

/-- Descent failure is exactly failure of the fiber law
(110 Theorem 1 existence half, `exists_descent_iff_fiber_law`). -/
theorem descentFailure_iff_not_fiber_law {X : Type u} {M : Type v}
    (p : X → M) (T : X → X) :
    DescentFailure p T
      ↔ ¬ ∀ a b, p a = p b → p (T a) = p (T b) := by
  unfold DescentFailure
  rw [exists_descent_iff_fiber_law]

/-- A single obstructed pair in one fiber witnesses descent
failure (positive detection). -/
theorem descentFailure_of_pair {X : Type u} {M : Type v}
    {p : X → M} {T : X → X} {a b : X}
    (hab : p a = p b) (hne : p (T a) ≠ p (T b)) :
    DescentFailure p T := by
  rintro ⟨Tbar, h⟩
  apply hne
  rw [← h a, ← h b, hab]

/-- 110 Theorem 2: the selected map always exists, and it is the
descended map (`S ∘ p = p ∘ T` pointwise) exactly when the fiber
law holds. Constructive; the section is supplied data. -/
theorem selectedMap_descends_iff {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X}
    (hsec : ∀ m, p (i m) = m) :
    (∀ x, selectedMap p i T (p x) = p (T x))
      ↔ ∀ a b, p a = p b → p (T a) = p (T b) := by
  constructor
  · intro h a b hab
    have ha := h a
    have hb := h b
    unfold selectedMap at ha hb
    rw [hab] at ha
    exact ha.symm.trans hb
  · intro hlaw x
    unfold selectedMap
    apply hlaw
    rw [hsec]

/-- Theorem 2 corollary: descent failure is exactly the selected
map failing to descend, for every supplied section. No section is
privileged. -/
theorem descentFailure_iff_selectedMap_not_descends
    {X : Type u} {M : Type v} {p : X → M} {i : M → X} {T : X → X}
    (hsec : ∀ m, p (i m) = m) :
    DescentFailure p T
      ↔ ¬ ∀ x, selectedMap p i T (p x) = p (T x) := by
  rw [descentFailure_iff_not_fiber_law,
    ← selectedMap_descends_iff hsec]

/-- Exact descent forces the composition defect to vanish
(110 Boundary: "exact descent of an action forces the discrete
composition defect to vanish; the converse is not claimed" --
the converse direction is `compositionDefect_descentFailure`
contraposed, i.e. vanishing defect does not imply descent;
see the toggle and descent-failure models in §4). -/
theorem not_compositionDefect_of_descent {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X}
    (hsec : ∀ m, p (i m) = m)
    (hdesc : ∃ Tbar : M → M, ∀ x, Tbar (p x) = p (T x)) :
    ¬ CompositionDefect p i T := by
  obtain ⟨Tbar, hTbar⟩ := hdesc
  have hlaw : ∀ a b, p a = p b → p (T a) = p (T b) := by
    intro a b hab
    rw [← hTbar a, ← hTbar b, hab]
  rintro ⟨m, hm⟩
  apply hm
  unfold selectedMap
  show p (T (T (i m))) = p (T (i (p (T (i m)))))
  apply hlaw
  rw [hsec]

/-- Implication 1 of 3: composition defect ⇒ descent failure. -/
theorem compositionDefect_descentFailure {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X}
    (hsec : ∀ m, p (i m) = m)
    (h : CompositionDefect p i T) : DescentFailure p T := by
  intro hdesc
  exact not_compositionDefect_of_descent hsec hdesc h

/-- Literal invariance forces the composition defect to vanish:
if `T (i m)` is already on the section image, projecting it
changes nothing, so selected maps compose. -/
theorem not_compositionDefect_of_literalInvariance
    {X : Type u} {M : Type v} {p : X → M} {i : M → X} {T : X → X}
    (h : LiteralInvariance p i T) :
    ¬ CompositionDefect p i T := by
  rintro ⟨m, hm⟩
  apply hm
  unfold selectedMap
  show p (T (T (i m))) = p (T (i (p (T (i m)))))
  rw [← h m]

/-- Composition defect excludes literal invariance,
constructively. -/
theorem not_literalInvariance_of_compositionDefect
    {X : Type u} {M : Type v} {p : X → M} {i : M → X} {T : X → X}
    (h : CompositionDefect p i T) :
    ¬ LiteralInvariance p i T :=
  fun hli => not_compositionDefect_of_literalInvariance hli h

/-- Implication 2 of 3: composition defect ⇒ escape. The step
from `¬ LiteralInvariance` to an exhibited escaping point is
classical (search over `M`); the constructive content is
`not_literalInvariance_of_compositionDefect`. Footprint is
classified in the axiom audit as a classical existence step, not
a detector computation: on the finite models of §4 the witness
is exhibited explicitly. -/
theorem compositionDefect_escape {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X}
    (h : CompositionDefect p i T) : Escape p i T := by
  classical
  by_cases hesc : Escape p i T
  · exact hesc
  · exfalso
    apply not_literalInvariance_of_compositionDefect h
    intro m
    by_cases hm : T (i m) = i (p (T (i m)))
    · exact hm
    · exact absurd ⟨m, hm⟩ hesc

/-- Implication 3 of 3: literal invariance ⇒ observational zero,
for any reflexive zero relation. -/
theorem observationalZero_of_literalInvariance
    {X : Type u} {M : Type v} {p : X → M} {i : M → X} {T : X → X}
    {Z : X → X → Prop} (hZ : ∀ x, Z x x)
    (h : LiteralInvariance p i T) :
    ObservationalZero p i T Z := by
  intro m
  generalize hy : i (p (T (i m))) = y
  have h1 : T (i m) = y := by rw [← hy]; exact h m
  rw [h1]
  exact hZ y

/-- The manuscript's one recorded observational-zero direction:
a total zero relation makes the escape residual observationally
zero regardless of literal escape. -/
theorem observationalZero_of_total {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X} {Z : X → X → Prop}
    (hZ : ∀ x y, Z x y) : ObservationalZero p i T Z :=
  fun m => hZ _ _

/-- With the equality zero relation, observational zero is
literal invariance: the declared test decides how much of the
escape residual is seen. -/
theorem observationalZero_eq_iff_literalInvariance
    {X : Type u} {M : Type v} {p : X → M} {i : M → X} {T : X → X} :
    ObservationalZero p i T (· = ·) ↔ LiteralInvariance p i T :=
  Iff.rfl

/-- Failure of observational zero (reflexive `Z`) exhibits
escape. Classical search step, as in
`compositionDefect_escape`; finite models exhibit the witness. -/
theorem escape_of_not_observationalZero {X : Type u} {M : Type v}
    {p : X → M} {i : M → X} {T : X → X} {Z : X → X → Prop}
    (hZ : ∀ x, Z x x) (h : ¬ ObservationalZero p i T Z) :
    Escape p i T := by
  classical
  by_cases hesc : Escape p i T
  · exact hesc
  · exfalso
    apply h
    apply observationalZero_of_literalInvariance hZ
    intro m
    by_cases hm : T (i m) = i (p (T (i m)))
    · exact hm
    · exact absurd ⟨m, hm⟩ hesc

/-! ## 3. Proposition 3: the derived class map -/

/-- Prop 3, surjectivity: the class map of a supplied equivalence
(ZeroRel as a `Setoid`) is surjective. -/
theorem classMap_surjective {X : Type u} (s : Setoid X) :
    Function.Surjective (Quotient.mk s) :=
  fun q => Quotient.exists_rep q

/-- Prop 3, kernel: classes agree exactly on the zero relation. -/
theorem classMap_eq_iff {X : Type u} (s : Setoid X) (a b : X) :
    Quotient.mk s a = Quotient.mk s b ↔ a ≈ b :=
  ⟨Quotient.exact, Quotient.sound⟩

/-- Prop 3, no determined section: when the quotient identifies
two distinct marks, there are two distinct sections of the class
map, so the quotient data alone does not supply split data.
Construction is classical (a section of a surjection, modified
at the identified class to each of the two marks); footprint
classified in the axiom audit as arbitrary-extension choice. -/
theorem exists_two_sections_of_identified {X : Type u}
    (s : Setoid X) {a b : X} (hab : a ≈ b) (hne : a ≠ b) :
    ∃ i j : Quotient s → X,
      (∀ q, Quotient.mk s (i q) = q)
        ∧ (∀ q, Quotient.mk s (j q) = q) ∧ i ≠ j := by
  classical
  -- a section from surjectivity, by choice of representative
  have hsec : ∃ i : Quotient s → X, ∀ q, Quotient.mk s (i q) = q := by
    refine ⟨fun q => Classical.choose (Quotient.exists_rep q),
      fun q => Classical.choose_spec (Quotient.exists_rep q)⟩
  obtain ⟨i₀, hi₀⟩ := hsec
  refine ⟨fun q => if q = Quotient.mk s a then a else i₀ q,
    fun q => if q = Quotient.mk s a then b else i₀ q, ?_, ?_, ?_⟩
  · intro q
    show Quotient.mk s (if q = Quotient.mk s a then a else i₀ q) = q
    by_cases hq : q = Quotient.mk s a
    · rw [if_pos hq, ← hq]
    · rw [if_neg hq]; exact hi₀ q
  · intro q
    show Quotient.mk s (if q = Quotient.mk s a then b else i₀ q) = q
    by_cases hq : q = Quotient.mk s a
    · rw [if_pos hq]
      exact (Quotient.sound hab).symm.trans hq.symm
    · rw [if_neg hq]; exact hi₀ q
  · intro hij
    have h := congrFun hij (Quotient.mk s a)
    have h2 : a = b := by simpa using h
    exact hne h2

/-! ## 4. The Bool × Bool models and the separation graph

Carrier `X = Bool × Bool`, report `p (a, b) = a`, section
`i (a) = (a, false)`, as in the manuscript. Each model theorem
states its full predicate pattern (observational zero at both
the equality and the total zero relation); the 27
non-implications are then read off the patterns. Exhaustive
control: all 256 maps `T` × all 15 zero-relation partitions
realize exactly 16 truth patterns, and the three implications
of §2 are the only ones that hold (`controls_six.py`). -/

/-- Manuscript report: first coordinate. -/
@[reducible] def p0 : Bool × Bool → Bool := Prod.fst

/-- Manuscript section: `i (a) = (a, false)`. -/
@[reducible] def i0 : Bool → Bool × Bool := fun a => (a, false)

theorem section_p0_i0 : ∀ m, p0 (i0 m) = m := fun _ => rfl

/-- Identity model: nothing happens. -/
theorem model_identity :
    ¬ Escape p0 i0 id ∧ ¬ DescentFailure p0 id
      ∧ ¬ ProjectedMotion p0 i0 id
      ∧ ¬ CompositionDefect p0 i0 id
      ∧ LiteralInvariance p0 i0 id
      ∧ ObservationalZero p0 i0 id (· = ·) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro hfail
  exact hfail ⟨id, fun x => rfl⟩

/-- Flip the reported bit: projected motion, no escape, descent
exact (manuscript: "flip the reported bit; no escape"). -/
theorem model_flip_reported :
    ¬ Escape p0 i0 (fun x => (!x.1, x.2))
      ∧ ¬ DescentFailure p0 (fun x => (!x.1, x.2))
      ∧ ProjectedMotion p0 i0 (fun x => (!x.1, x.2))
      ∧ ¬ CompositionDefect p0 i0 (fun x => (!x.1, x.2))
      ∧ LiteralInvariance p0 i0 (fun x => (!x.1, x.2))
      ∧ ObservationalZero p0 i0 (fun x => (!x.1, x.2)) (· = ·) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro hfail
  exact hfail ⟨fun m => !m, fun x => rfl⟩

/-- Toggle the hidden bit: escape beside exact descent
(manuscript countermodel 1). Observational zero fails at the
equality test and holds at the total test: the manuscript's
one recorded direction, with literal difference present. -/
theorem model_toggle_hidden :
    Escape p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ DescentFailure p0 (fun x => (x.1, !x.2))
      ∧ ¬ ProjectedMotion p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ CompositionDefect p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (x.1, !x.2)) (· = ·)
      ∧ ObservationalZero p0 i0 (fun x => (x.1, !x.2))
          (fun _ _ => True) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide,
    by decide⟩
  intro hfail
  exact hfail ⟨id, fun x => rfl⟩

/-- Selected points fixed, off-section points leak across fibers:
descent failure with literal invariance, no escape, no projected
motion, no composition defect (manuscript countermodel 2). -/
theorem model_descent_failure :
    ¬ Escape p0 i0 (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ DescentFailure p0
          (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ ¬ ProjectedMotion p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ ¬ CompositionDefect p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ LiteralInvariance p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ ObservationalZero p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false)) (· = ·) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  apply descentFailure_of_pair (a := (false, false)) (b := (false, true))
  · rfl
  · decide

/-- Flip both bits: escape and projected motion, descent exact,
no composition defect. -/
theorem model_flip_both :
    Escape p0 i0 (fun x => (!x.1, !x.2))
      ∧ ¬ DescentFailure p0 (fun x => (!x.1, !x.2))
      ∧ ProjectedMotion p0 i0 (fun x => (!x.1, !x.2))
      ∧ ¬ CompositionDefect p0 i0 (fun x => (!x.1, !x.2))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (!x.1, !x.2))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (!x.1, !x.2)) (· = ·) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro hfail
  exact hfail ⟨fun m => !m, fun x => rfl⟩

/-- The manuscript's composition-defect model
`T (a, b) = (b, ¬a)`: selected maps `S₁ = const false`,
`S₂ = ¬`, so `S₂ ≠ S₁ ∘ S₁`. Escape, descent failure, and
projected motion all present. -/
theorem model_composition_defect :
    Escape p0 i0 (fun x => (x.2, !x.1))
      ∧ DescentFailure p0 (fun x => (x.2, !x.1))
      ∧ ProjectedMotion p0 i0 (fun x => (x.2, !x.1))
      ∧ CompositionDefect p0 i0 (fun x => (x.2, !x.1))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (x.2, !x.1))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (x.2, !x.1)) (· = ·)
      ∧ ObservationalZero p0 i0 (fun x => (x.2, !x.1))
          (fun _ _ => True) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide,
    by decide⟩
  apply descentFailure_of_pair (a := (false, false)) (b := (false, true))
  · rfl
  · decide

/-- Composition defect without projected motion: the selected
map is the identity, yet selected maps fail to compose. Found
by exhaustive search over the 256 maps (`controls_six.py`);
not a manuscript model. -/
theorem model_defect_no_motion :
    Escape p0 i0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false))
      ∧ DescentFailure p0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false))
      ∧ ¬ ProjectedMotion p0 i0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false))
      ∧ CompositionDefect p0 i0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false)) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  apply descentFailure_of_pair (a := (true, false)) (b := (true, true))
  · rfl
  · decide

/-! ### The 27 non-implications, read off the models

Each theorem is a separation witness: antecedent holds,
consequent fails, on an explicit model above. Together with
§2's three implications and the negation relations, this
decides all 30 directed pairs. -/

theorem sep_escape_descentFailure :
    Escape p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ DescentFailure p0 (fun x => (x.1, !x.2)) :=
  ⟨model_toggle_hidden.1, model_toggle_hidden.2.1⟩

theorem sep_escape_projectedMotion :
    Escape p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ ProjectedMotion p0 i0 (fun x => (x.1, !x.2)) :=
  ⟨model_toggle_hidden.1, model_toggle_hidden.2.2.1⟩

theorem sep_escape_compositionDefect :
    Escape p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ CompositionDefect p0 i0 (fun x => (x.1, !x.2)) :=
  ⟨model_toggle_hidden.1, model_toggle_hidden.2.2.2.1⟩

theorem sep_escape_literalInvariance :
    Escape p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (x.1, !x.2)) :=
  ⟨model_toggle_hidden.1, model_toggle_hidden.2.2.2.2.1⟩

theorem sep_escape_observationalZero :
    Escape p0 i0 (fun x => (x.1, !x.2))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (x.1, !x.2)) (· = ·) :=
  ⟨model_toggle_hidden.1, model_toggle_hidden.2.2.2.2.2.1⟩

theorem sep_descentFailure_escape :
    DescentFailure p0 (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ ¬ Escape p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false)) :=
  ⟨model_descent_failure.2.1, model_descent_failure.1⟩

theorem sep_descentFailure_projectedMotion :
    DescentFailure p0 (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ ¬ ProjectedMotion p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false)) :=
  ⟨model_descent_failure.2.1, model_descent_failure.2.2.1⟩

theorem sep_descentFailure_compositionDefect :
    DescentFailure p0 (fun x => if x.2 then (!x.1, true) else (x.1, false))
      ∧ ¬ CompositionDefect p0 i0
          (fun x => if x.2 then (!x.1, true) else (x.1, false)) :=
  ⟨model_descent_failure.2.1, model_descent_failure.2.2.2.1⟩

theorem sep_descentFailure_literalInvariance :
    DescentFailure p0 (fun x => (x.2, !x.1))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (x.2, !x.1)) :=
  ⟨model_composition_defect.2.1, model_composition_defect.2.2.2.2.1⟩

theorem sep_descentFailure_observationalZero :
    DescentFailure p0 (fun x => (x.2, !x.1))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (x.2, !x.1)) (· = ·) :=
  ⟨model_composition_defect.2.1, model_composition_defect.2.2.2.2.2.1⟩

theorem sep_projectedMotion_escape :
    ProjectedMotion p0 i0 (fun x => (!x.1, x.2))
      ∧ ¬ Escape p0 i0 (fun x => (!x.1, x.2)) :=
  ⟨model_flip_reported.2.2.1, model_flip_reported.1⟩

theorem sep_projectedMotion_descentFailure :
    ProjectedMotion p0 i0 (fun x => (!x.1, x.2))
      ∧ ¬ DescentFailure p0 (fun x => (!x.1, x.2)) :=
  ⟨model_flip_reported.2.2.1, model_flip_reported.2.1⟩

theorem sep_projectedMotion_compositionDefect :
    ProjectedMotion p0 i0 (fun x => (!x.1, x.2))
      ∧ ¬ CompositionDefect p0 i0 (fun x => (!x.1, x.2)) :=
  ⟨model_flip_reported.2.2.1, model_flip_reported.2.2.2.1⟩

theorem sep_projectedMotion_literalInvariance :
    ProjectedMotion p0 i0 (fun x => (!x.1, !x.2))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (!x.1, !x.2)) :=
  ⟨model_flip_both.2.2.1, model_flip_both.2.2.2.2.1⟩

theorem sep_projectedMotion_observationalZero :
    ProjectedMotion p0 i0 (fun x => (!x.1, !x.2))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (!x.1, !x.2)) (· = ·) :=
  ⟨model_flip_both.2.2.1, model_flip_both.2.2.2.2.2⟩

theorem sep_compositionDefect_projectedMotion :
    CompositionDefect p0 i0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false))
      ∧ ¬ ProjectedMotion p0 i0 (fun x => match x with
        | (true, false) => (true, true)
        | (true, true) => (false, false)
        | _ => (false, false)) :=
  ⟨model_defect_no_motion.2.2.2.1, model_defect_no_motion.2.2.1⟩

theorem sep_compositionDefect_literalInvariance :
    CompositionDefect p0 i0 (fun x => (x.2, !x.1))
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (x.2, !x.1)) :=
  ⟨model_composition_defect.2.2.2.1,
    model_composition_defect.2.2.2.2.1⟩

theorem sep_compositionDefect_observationalZero :
    CompositionDefect p0 i0 (fun x => (x.2, !x.1))
      ∧ ¬ ObservationalZero p0 i0 (fun x => (x.2, !x.1)) (· = ·) :=
  ⟨model_composition_defect.2.2.2.1,
    model_composition_defect.2.2.2.2.2.1⟩

theorem sep_literalInvariance_escape :
    LiteralInvariance p0 i0 id ∧ ¬ Escape p0 i0 id :=
  ⟨model_identity.2.2.2.2.1, model_identity.1⟩

theorem sep_literalInvariance_descentFailure :
    LiteralInvariance p0 i0 (fun x => (!x.1, x.2))
      ∧ ¬ DescentFailure p0 (fun x => (!x.1, x.2)) :=
  ⟨model_flip_reported.2.2.2.2.1, model_flip_reported.2.1⟩

theorem sep_literalInvariance_projectedMotion :
    LiteralInvariance p0 i0 id ∧ ¬ ProjectedMotion p0 i0 id :=
  ⟨model_identity.2.2.2.2.1, model_identity.2.2.1⟩

theorem sep_literalInvariance_compositionDefect :
    LiteralInvariance p0 i0 id ∧ ¬ CompositionDefect p0 i0 id :=
  ⟨model_identity.2.2.2.2.1, model_identity.2.2.2.1⟩

theorem sep_observationalZero_escape :
    ObservationalZero p0 i0 id (· = ·) ∧ ¬ Escape p0 i0 id :=
  ⟨model_identity.2.2.2.2.2, model_identity.1⟩

theorem sep_observationalZero_descentFailure :
    ObservationalZero p0 i0 id (· = ·) ∧ ¬ DescentFailure p0 id :=
  ⟨model_identity.2.2.2.2.2, model_identity.2.1⟩

theorem sep_observationalZero_projectedMotion :
    ObservationalZero p0 i0 id (· = ·)
      ∧ ¬ ProjectedMotion p0 i0 id :=
  ⟨model_identity.2.2.2.2.2, model_identity.2.2.1⟩

theorem sep_observationalZero_compositionDefect :
    ObservationalZero p0 i0 id (· = ·)
      ∧ ¬ CompositionDefect p0 i0 id :=
  ⟨model_identity.2.2.2.2.2, model_identity.2.2.2.1⟩

/-- The manuscript's observational-zero converse, refuted:
observational zero at the total test with literal escape
present, so observational zero does not imply literal
invariance. The manuscript claims only the forward direction;
this records that the converse is false, not merely unclaimed. -/
theorem sep_observationalZero_literalInvariance :
    ObservationalZero p0 i0 (fun x => (x.1, !x.2)) (fun _ _ => True)
      ∧ ¬ LiteralInvariance p0 i0 (fun x => (x.1, !x.2)) :=
  ⟨model_toggle_hidden.2.2.2.2.2.2, model_toggle_hidden.2.2.2.2.1⟩

end Aleph.Discovery.SixPredicates

-- Axiom audit (regenerated into AXIOM_AUDIT.txt from compile output)
#print axioms Aleph.Discovery.SixPredicates.not_escape_of_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.not_literalInvariance_of_escape
#print axioms Aleph.Discovery.SixPredicates.literalInvariance_iff_not_escape
#print axioms Aleph.Discovery.SixPredicates.descentFailure_iff_not_fiber_law
#print axioms Aleph.Discovery.SixPredicates.descentFailure_of_pair
#print axioms Aleph.Discovery.SixPredicates.selectedMap_descends_iff
#print axioms Aleph.Discovery.SixPredicates.descentFailure_iff_selectedMap_not_descends
#print axioms Aleph.Discovery.SixPredicates.not_compositionDefect_of_descent
#print axioms Aleph.Discovery.SixPredicates.compositionDefect_descentFailure
#print axioms Aleph.Discovery.SixPredicates.not_literalInvariance_of_compositionDefect
#print axioms Aleph.Discovery.SixPredicates.not_compositionDefect_of_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.compositionDefect_escape
#print axioms Aleph.Discovery.SixPredicates.observationalZero_of_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.observationalZero_of_total
#print axioms Aleph.Discovery.SixPredicates.observationalZero_eq_iff_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.escape_of_not_observationalZero
#print axioms Aleph.Discovery.SixPredicates.classMap_surjective
#print axioms Aleph.Discovery.SixPredicates.classMap_eq_iff
#print axioms Aleph.Discovery.SixPredicates.exists_two_sections_of_identified
#print axioms Aleph.Discovery.SixPredicates.section_p0_i0
#print axioms Aleph.Discovery.SixPredicates.model_identity
#print axioms Aleph.Discovery.SixPredicates.model_flip_reported
#print axioms Aleph.Discovery.SixPredicates.model_toggle_hidden
#print axioms Aleph.Discovery.SixPredicates.model_descent_failure
#print axioms Aleph.Discovery.SixPredicates.model_flip_both
#print axioms Aleph.Discovery.SixPredicates.model_composition_defect
#print axioms Aleph.Discovery.SixPredicates.model_defect_no_motion
#print axioms Aleph.Discovery.SixPredicates.sep_escape_descentFailure
#print axioms Aleph.Discovery.SixPredicates.sep_escape_projectedMotion
#print axioms Aleph.Discovery.SixPredicates.sep_escape_compositionDefect
#print axioms Aleph.Discovery.SixPredicates.sep_escape_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.sep_escape_observationalZero
#print axioms Aleph.Discovery.SixPredicates.sep_descentFailure_escape
#print axioms Aleph.Discovery.SixPredicates.sep_descentFailure_projectedMotion
#print axioms Aleph.Discovery.SixPredicates.sep_descentFailure_compositionDefect
#print axioms Aleph.Discovery.SixPredicates.sep_descentFailure_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.sep_descentFailure_observationalZero
#print axioms Aleph.Discovery.SixPredicates.sep_projectedMotion_escape
#print axioms Aleph.Discovery.SixPredicates.sep_projectedMotion_descentFailure
#print axioms Aleph.Discovery.SixPredicates.sep_projectedMotion_compositionDefect
#print axioms Aleph.Discovery.SixPredicates.sep_projectedMotion_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.sep_projectedMotion_observationalZero
#print axioms Aleph.Discovery.SixPredicates.sep_compositionDefect_projectedMotion
#print axioms Aleph.Discovery.SixPredicates.sep_compositionDefect_literalInvariance
#print axioms Aleph.Discovery.SixPredicates.sep_compositionDefect_observationalZero
#print axioms Aleph.Discovery.SixPredicates.sep_literalInvariance_escape
#print axioms Aleph.Discovery.SixPredicates.sep_literalInvariance_descentFailure
#print axioms Aleph.Discovery.SixPredicates.sep_literalInvariance_projectedMotion
#print axioms Aleph.Discovery.SixPredicates.sep_literalInvariance_compositionDefect
#print axioms Aleph.Discovery.SixPredicates.sep_observationalZero_escape
#print axioms Aleph.Discovery.SixPredicates.sep_observationalZero_descentFailure
#print axioms Aleph.Discovery.SixPredicates.sep_observationalZero_projectedMotion
#print axioms Aleph.Discovery.SixPredicates.sep_observationalZero_compositionDefect
#print axioms Aleph.Discovery.SixPredicates.sep_observationalZero_literalInvariance
