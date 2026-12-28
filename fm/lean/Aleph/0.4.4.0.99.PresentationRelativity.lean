import Aleph.«0.4.4.0.97.PresentationDescent»
import Aleph.«0.4.4.0.17.Compression»
import Aleph.«1.2.0.0.6.NoOutside»
import Aleph.«0.4.4.0.56.Generator»

/-!
# Aleph.«0.4.4.0.99.PresentationRelativity»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/PresentationRelativity.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 862da7363a07b257db7536088d74b5586cb0e0e5631065672655e32529e4aac9 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.GenesisDerivation.Derivation.PresentationRelativity
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   Renamed        : 2026-10-27, directory and namespace names only (lean4/RENAMES.json).
   AuthorityEffect: None. -/

/-!
# Comparison-forced refinement and presentation-relative classification

This module composes three already proved parts of the development:

* `Compression` supplies finite signatures, fibers, factorization, and
  exact class counting.
* `NoOutside` supplies the operational support projection and the
  represented certification panel.
* `Generator` supplies one horizon-free obstruction family under its
  declared depth-one profile.

Identity is the equality of induced fiber relations. Mutual
factorization is proved equivalent to that identity. A directional
residual carries the exact pair identified by one presentation and
separated by another. If a comparison map `q` does not factor through
a compression `p`, finite represented search extracts such a residual.
Every map `r` that both refines `p` and carries `q` must split the pair,
and its represented class count is strictly larger. The comparison
forces the split. The necessity theorem selects no refinement; a later
theorem constructs one ordered-first-match joint refinement from the
supplied `D`, `p`, and `q`, without claiming it is natural or preferred.

The operational examples are likewise indexed by supplied
presentations. The support projection identifies records that a
support-plus-notes view separates; extending a represented panel can
change its certificate while leaving the stored world unchanged; and
two declared generator profiles classify one pair differently.

## Scope and nonclaims

* The forced-split theorem is a finite common-carrier result over a
  represented list of natural numbers. The heterogeneous transport
  version remains separate.
* The comparison `q` is supplied. Nothing here generates a first
  presentation, a physical time, or a distinguished external fact.
* A required split does not make the complete repair unique, natural,
  or preferred.
* `supportNotesView` is complete only for the seven fields of the
  declared `World` record. It is not an observer-complete view.
* The `Metatheory` namespace diagnoses an attempted all-view predicate
  by using ambient Lean functions. Those functions are not stored in
  `World`, admitted to `CWorld`, or produced by replay.
* The module does not turn `ABSOLUTE_NO_OUTSIDE_UNFORMULABLE` into a
  theorem that an absolute outside is either present or absent.
* No self-evaluation interface is defined, so no general self-cutting
  or self-certification theorem is claimed.
-/

namespace PresentationRelativity

open Compression Represented NoOutside Generator RefusalFrontier

/-! ## 1. Relative identity is mutual factorization -/

/-- Two presentations induce the same identity relation on `D` exactly
when their fiber equalities agree at every represented pair. -/
def FiberIdentityOn (D : List Nat) (p q : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ y, y ∈ D → (p x = p y ↔ q x = q y)

/-- Presentation identity on `D`: each presentation factors through
the other. This is relative identity, not equality of function bytes or
an unindexed identity claim. -/
def PresentationIdentityOn (D : List Nat) (p q : Nat → Nat) : Prop :=
  FactorsOn D p q ∧ FactorsOn D q p

theorem presentationIdentity_iff_fiberIdentity
    (D : List Nat) (p q : Nat → Nat) :
    PresentationIdentityOn D p q ↔ FiberIdentityOn D p q := by
  constructor
  · rintro ⟨hpq, hqp⟩ x hx y hy
    have hpq' := (factors_iff_fiberConstant D p q).mp hpq
    have hqp' := (factors_iff_fiberConstant D q p).mp hqp
    exact ⟨hpq' x hx y hy, hqp' x hx y hy⟩
  · intro h
    constructor
    · apply (factors_iff_fiberConstant D p q).mpr
      intro x hx y hy hp
      exact (h x hx y hy).mp hp
    · apply (factors_iff_fiberConstant D q p).mpr
      intro x hx y hy hq
      exact (h x hx y hy).mpr hq

/-- A typed directional residual: `p` identifies the represented pair
while `q` separates it. The witness is the relative non-identity; no
spatial inside or outside predicate occurs. -/
structure DirectionalResidual
    (D : List Nat) (p q : Nat → Nat) where
  left : Nat
  right : Nat
  left_mem : left ∈ D
  right_mem : right ∈ D
  identified : p left = p right
  separated : q left ≠ q right

theorem directionalResidual_refutes_identity
    {D : List Nat} {p q : Nat → Nat}
    (residual : DirectionalResidual D p q) :
    ¬ PresentationIdentityOn D p q := by
  intro hid
  have hpq := (factors_iff_fiberConstant D p q).mp hid.1
  exact residual.separated
    (hpq residual.left residual.left_mem residual.right
      residual.right_mem residual.identified)

/-- Relative identity has empty residual in both directions. Emptiness
means that neither presentation merges a represented pair separated by
the other. -/
def ResidualEmptyOn (D : List Nat) (p q : Nat → Nat) : Prop :=
  (¬ Nonempty (DirectionalResidual D p q)) ∧
    (¬ Nonempty (DirectionalResidual D q p))

theorem presentationIdentity_iff_residualEmpty
    (D : List Nat) (p q : Nat → Nat) :
    PresentationIdentityOn D p q ↔ ResidualEmptyOn D p q := by
  constructor
  · intro hid
    constructor
    · rintro ⟨residual⟩
      exact directionalResidual_refutes_identity residual hid
    · rintro ⟨residual⟩
      exact directionalResidual_refutes_identity residual ⟨hid.2, hid.1⟩
  · rintro ⟨hpqEmpty, hqpEmpty⟩
    constructor
    · apply (factors_iff_fiberConstant D p q).mpr
      intro x hx y hy hp
      cases hq : decide (q x = q y) with
      | true => exact of_decide_eq_true hq
      | false =>
        exact False.elim (hpqEmpty ⟨⟨x, y, hx, hy, hp,
          of_decide_eq_false hq⟩⟩)
    · apply (factors_iff_fiberConstant D q p).mpr
      intro x hx y hy hq
      cases hp : decide (p x = p y) with
      | true => exact of_decide_eq_true hp
      | false =>
        exact False.elim (hqpEmpty ⟨⟨x, y, hx, hy, hq,
          of_decide_eq_false hp⟩⟩)

/-- Relative presentation identity is itself an equivalence relation.
No external equality of presentations is required. -/
theorem presentationIdentity_equivalence (D : List Nat) :
    Equivalence (PresentationIdentityOn D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    apply (presentationIdentity_iff_fiberIdentity D p p).mpr
    intro x hx y hy
    exact Iff.rfl
  · intro p q hpq
    apply (presentationIdentity_iff_fiberIdentity D q p).mpr
    intro x hx y hy
    exact ((presentationIdentity_iff_fiberIdentity D p q).mp hpq
      x hx y hy).symm
  · intro p q r hpq hqr
    apply (presentationIdentity_iff_fiberIdentity D p r).mpr
    intro x hx y hy
    exact ((presentationIdentity_iff_fiberIdentity D p q).mp hpq
      x hx y hy).trans
        ((presentationIdentity_iff_fiberIdentity D q r).mp hqr
          x hx y hy)

/-- A presentation compared only with itself has empty residual. This
is the exact self-comparison statement; it is not a general theorem
about evaluators certifying their own completeness. -/
theorem self_comparison_has_empty_residual
    (D : List Nat) (p : Nat → Nat) :
    ResidualEmptyOn D p p :=
  (presentationIdentity_iff_residualEmpty D p p).mp
    ((presentationIdentity_equivalence D).refl p)

/-- Identity relative to a declared question family means having
exactly the same fibers as the family's ordered first-match signature
presentation. The encoding is relative to the supplied `D` and `Q`; it
is not a natural representative selector. -/
def IdentityRelativeToQuestions
    (D : List Nat) (Q : List (Nat → Nat)) (p : Nat → Nat) : Prop :=
  PresentationIdentityOn D p (pQ D Q)

theorem identityRelativeToQuestions_iff
    (D : List Nat) (Q : List (Nat → Nat)) (p : Nat → Nat) :
    IdentityRelativeToQuestions D Q p ↔
      ∀ x, x ∈ D → ∀ y, y ∈ D →
        (p x = p y ↔ SigEq Q x y) := by
  constructor
  · intro h x hx y hy
    have hfib :=
      (presentationIdentity_iff_fiberIdentity D p (pQ D Q)).mp h
    exact (hfib x hx y hy).trans (pQ_exact D Q x hx y hy)
  · intro h
    apply (presentationIdentity_iff_fiberIdentity D p (pQ D Q)).mpr
    intro x hx y hy
    exact (h x hx y hy).trans (pQ_exact D Q x hx y hy).symm

/-- A directional residual based at `x`: `p` identifies `x` with one
represented point that `q` separates from it. -/
def DirectionalResidualAt
    (D : List Nat) (p q : Nat → Nat) (x : Nat) : Prop :=
  ∃ y, y ∈ D ∧ p x = p y ∧ q x ≠ q y

/-- The existing family split characterization is exactly a
directional relative non-identity between the declared signature
presentations of the source and extended question families. -/
theorem splitsAt_iff_directionalResidualAt
    (D : List Nat) (Q Q' : List (Nat → Nat))
    (x : Nat) (hx : x ∈ D) :
    SplitsAt D Q Q' x ↔
      DirectionalResidualAt D (pQ D Q) (pQ D Q') x := by
  constructor
  · rintro ⟨y, hy, hQ, hQ'⟩
    refine ⟨y, hy, (pQ_exact D Q x hx y hy).mpr hQ, ?_⟩
    intro hp
    exact hQ' ((pQ_exact D Q' x hx y hy).mp hp)
  · rintro ⟨y, hy, hp, hp'⟩
    refine ⟨y, hy, (pQ_exact D Q x hx y hy).mp hp, ?_⟩
    intro hQ'
    exact hp' ((pQ_exact D Q' x hx y hy).mpr hQ')

/-- Enlarging a question family makes its declared signature
presentation refine the source presentation. The direction is
`new → old`: the old map factors through the new map. -/
theorem family_enlargement_refines
    (D : List Nat) (Q Q' : List (Nat → Nat))
    (hsub : ∀ q, q ∈ Q → q ∈ Q') :
    FactorsOn D (pQ D Q') (pQ D Q) := by
  apply (factors_iff_fiberConstant D (pQ D Q') (pQ D Q)).mpr
  intro x hx y hy hnew
  apply (pQ_exact D Q x hx y hy).mpr
  apply enlarge_refines Q Q' hsub x y
  exact (pQ_exact D Q' x hx y hy).mp hnew

/-- A class split is precisely a failure of the second family to factor
through the first family. Hence the two declared signature presentations
are not relatively identical. This theorem does not by itself assert
that either family contains the other. -/
theorem family_split_refuses_relative_identity
    (D : List Nat) (Q Q' : List (Nat → Nat))
    (x : Nat) (hx : x ∈ D) (hs : SplitsAt D Q Q' x) :
    ¬ PresentationIdentityOn D (pQ D Q) (pQ D Q') := by
  obtain ⟨y, hy, hp, hp'⟩ :=
    (splitsAt_iff_directionalResidualAt D Q Q' x hx).mp hs
  exact directionalResidual_refutes_identity
    ⟨x, y, hx, hy, hp, hp'⟩

/-- When `Q'` actually contains `Q`, a witnessed split makes the
enlargement a strict refinement: the new declared signature presentation
carries the old one, while mutual factorization fails. -/
theorem family_enlargement_split_is_strict
    (D : List Nat) (Q Q' : List (Nat → Nat))
    (hsub : ∀ q, q ∈ Q → q ∈ Q')
    (x : Nat) (hx : x ∈ D) (hs : SplitsAt D Q Q' x) :
    FactorsOn D (pQ D Q') (pQ D Q) ∧
      ¬ PresentationIdentityOn D (pQ D Q) (pQ D Q') :=
  ⟨family_enlargement_refines D Q Q' hsub,
    family_split_refuses_relative_identity D Q Q' x hx hs⟩

/-! ## 2. A factorization failure forces every adequate repair to split -/

/-- Strict class growth for an arbitrary map refinement. The premise
`FactorsOn D r p` says that the coarser presentation `p` factors through
the finer presentation `r`. -/
theorem classCount_lt_of_refinement_split
    (D : List Nat) (p r : Nat → Nat)
    (hrp : FactorsOn D r p)
    (x y : Nat) (hx : x ∈ D) (hy : y ∈ D)
    (hpxy : p x = p y) (hrxy : r x ≠ r y) :
    classCount D [p] < classCount D [r] := by
  have hfc := (factors_iff_fiberConstant D r p).mp hrp
  have hdet : ∀ a, a ∈ D → ∀ b, b ∈ D →
      sigList [r] a = sigList [r] b → sigList [p] a = sigList [p] b := by
    intro a ha b hb hab
    have hrab : r a = r b := by
      simpa [sigList] using hab
    have hpab := hfc a ha b hb hrab
    simpa [sigList] using hpab
  apply count_lt_of_split (sigList [r]) (sigList [p]) D hdet x y hx hy
  · simpa [sigList] using hpxy
  · intro h
    apply hrxy
    simpa [sigList] using h

/-- A failed finite comparison forces a fiber split in every adequate
repair. The output contains the exact collapsed/separated pair. For
every `r`, carrying both the old presentation and the comparison makes
that pair distinct and strictly increases the represented class count.
No particular `r` is selected. -/
theorem forced_split_of_factorization_failure
    (D : List Nat) (p q : Nat → Nat)
    (hfail : ¬ FactorsOn D p q) :
    ∃ x, x ∈ D ∧
      ∃ y, y ∈ D ∧
        p x = p y ∧ q x ≠ q y ∧
          ∀ r : Nat → Nat,
            FactorsOn D r p → FactorsOn D r q →
              r x ≠ r y ∧ classCount D [p] < classCount D [r] := by
  have hw :
      ∃ x, x ∈ D ∧
        ∃ y, y ∈ D ∧ p x = p y ∧ q x ≠ q y := by
    cases hd : decide (∃ x, x ∈ D ∧
        ∃ y, y ∈ D ∧ p x = p y ∧ q x ≠ q y) with
    | true => exact of_decide_eq_true hd
    | false =>
      have hnone := of_decide_eq_false hd
      have hfc : FiberConstant D p q := by
        intro x hx y hy hpxy
        cases hq : decide (q x = q y) with
        | true => exact of_decide_eq_true hq
        | false =>
          exact False.elim
            (hnone ⟨x, hx, y, hy, hpxy, of_decide_eq_false hq⟩)
      exact absurd ((factors_iff_fiberConstant D p q).mpr hfc) hfail
  obtain ⟨x, hx, y, hy, hpxy, hqxy⟩ := hw
  refine ⟨x, hx, y, hy, hpxy, hqxy, ?_⟩
  intro r hrp hrq
  have hfc := (factors_iff_fiberConstant D r q).mp hrq
  have hrxy : r x ≠ r y := fun h => hqxy (hfc x hx y hy h)
  exact ⟨hrxy,
    classCount_lt_of_refinement_split D p r hrp x y hx hy hpxy hrxy⟩

/-- A concrete joint presentation for two supplied comparisons. It is
the first-match signature presentation relative to ordered `D` and the
supplied pair `p`, `q`; no naturality or preferred-selection claim is
made. -/
def jointPresentation
    (D : List Nat) (p q : Nat → Nat) : Nat → Nat :=
  pQ D [p, q]

/-- The joint presentation carries its left comparison. -/
theorem jointPresentation_factors_left
    (D : List Nat) (p q : Nat → Nat) :
    FactorsOn D (jointPresentation D p q) p := by
  apply (factors_iff_fiberConstant D (jointPresentation D p q) p).mpr
  intro x hx y hy hjoint
  have hsig : SigEq [p, q] x y :=
    (pQ_exact D [p, q] x hx y hy).mp hjoint
  exact hsig p (by simp)

/-- The joint presentation carries its right comparison. -/
theorem jointPresentation_factors_right
    (D : List Nat) (p q : Nat → Nat) :
    FactorsOn D (jointPresentation D p q) q := by
  apply (factors_iff_fiberConstant D (jointPresentation D p q) q).mpr
  intro x hx y hy hjoint
  have hsig : SigEq [p, q] x y :=
    (pQ_exact D [p, q] x hx y hy).mp hjoint
  exact hsig q (by simp)

/-- Once a comparison `q` is supplied, its failure to factor through
`p` constructively yields a strictly finer joint presentation carrying
both maps. This produces one declared refinement relative to ordered
`D` and the supplied pair; it does not generate `q` or select a natural
repair. -/
theorem jointPresentation_strict_of_factorization_failure
    (D : List Nat) (p q : Nat → Nat)
    (hfail : ¬ FactorsOn D p q) :
    FactorsOn D (jointPresentation D p q) p ∧
      FactorsOn D (jointPresentation D p q) q ∧
        classCount D [p] <
          classCount D [jointPresentation D p q] := by
  obtain ⟨x, hx, y, hy, hp, hq, hall⟩ :=
    forced_split_of_factorization_failure D p q hfail
  have hleft := jointPresentation_factors_left D p q
  have hright := jointPresentation_factors_right D p q
  have hstrict := hall (jointPresentation D p q) hleft hright
  exact ⟨hleft, hright, hstrict.2⟩

/-- The finite failure theorem returns a typed relative non-identity
witness before it constrains repairs. -/
theorem directionalResidual_of_factorization_failure
    (D : List Nat) (p q : Nat → Nat)
    (hfail : ¬ FactorsOn D p q) :
    Nonempty (DirectionalResidual D p q) := by
  obtain ⟨x, hx, y, hy, hp, hq, _⟩ :=
    forced_split_of_factorization_failure D p q hfail
  exact ⟨⟨x, y, hx, hy, hp, hq⟩⟩

/-! ## 3. Presented polarity, and the ambient all-view diagnostic -/

def ViewIdentifies {X Y : Type} (view : X → Y) (x y : X) : Prop :=
  view x = view y

def ViewSeparates {X Y : Type} (view : X → Y) (x y : X) : Prop :=
  view x ≠ view y

namespace Metatheory

/-! These declarations diagnose what happens if the ambient language
tries to quantify over every view. They do not give the represented
kernel an all-view observer. -/

def AllViewsIdentify {X : Type} (x y : X) : Prop :=
  ∀ (Y : Type) (view : X → Y), ViewIdentifies view x y

/-- An attempted absolute identification predicate collapses to
metatheoretic equality because its ambient quantifier includes `id`. -/
theorem attempted_absolute_identification_collapses_to_equality
    {X : Type} (x y : X) :
    AllViewsIdentify x y ↔ x = y := by
  constructor
  · intro h
    exact h X id
  · intro h
    subst y
    intro Y view
    rfl

/-- The ambient constant and identity functions refute both attempted
universal polarities for a distinct pair. This is a diagnostic of the
absolutizing quantifier, not an object-level survey of views. -/
theorem attempted_absolute_polarities_are_refuted
    {X : Type} {x y : X} (hne : x ≠ y) :
    (¬ ∀ (Y : Type) (view : X → Y), ViewSeparates view x y) ∧
      (¬ ∀ (Y : Type) (view : X → Y), ViewIdentifies view x y) := by
  constructor
  · intro h
    exact (h Unit (fun _ => ())) rfl
  · intro h
    exact hne (h X id)

end Metatheory

/-! ## 4. `notes` is exactly the coordinate omitted by `supp` -/

def supportNotesView (w : World) : Supp × List Nat :=
  (supp w, w.notes)

/-- Within the declared seven-field `World` record, operational support
and notes together determine the record. This is record extensionality,
not completeness beyond the declared schema. -/
theorem world_eq_iff_support_eq_and_notes_eq (w w' : World) :
    w = w' ↔ supp w = supp w' ∧ w.notes = w'.notes := by
  constructor
  · intro h
    subst w'
    exact ⟨rfl, rfl⟩
  · intro h
    rcases w with ⟨d, v, r, f, b, a, n⟩
    rcases w' with ⟨d', v', r', f', b', a', n'⟩
    simp only [supp, Supp.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rfl

theorem supportNotesView_injective :
    Function.Injective supportNotesView := by
  intro w w' h
  apply (world_eq_iff_support_eq_and_notes_eq w w').mpr
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Two supplied records can be identified by operational support and
separated by the explicitly larger record view. Neither classification
is asserted without its view. -/
theorem support_identifies_while_supportNotes_separates
    {w w' : World}
    (hs : supp w = supp w') (hn : w.notes ≠ w'.notes) :
    ViewIdentifies supp w w' ∧
      ViewSeparates supportNotesView w w' := by
  exact ⟨hs, fun h => hn (congrArg Prod.snd h)⟩

/-- Changing only the represented-but-inert notes field cannot change
the enumerated operational results, for any supplied world and history.
The theorem compares two presentations of one declared record schema;
it does not name either one as an intrinsic inside or outside. -/
theorem notes_update_kernel_results_agree
    (w : World) (newNotes : List Nat)
    (history : List Event) (r : Req) :
    supp (replay history { w with notes := newNotes }) =
        supp (replay history w) ∧
      repairFamily (replay history { w with notes := newNotes }) r =
        repairFamily (replay history w) r ∧
      obstructedB (replay history { w with notes := newNotes }) r =
        obstructedB (replay history w) r ∧
      quiescentB (replay history { w with notes := newNotes }) =
        quiescentB (replay history w) := by
  exact effectual_outside_dichotomy
    { w with notes := newNotes } w rfl history r

/-! ## 5. Panel extension refines a represented joint quotient -/

/-- Joint non-separation is contravariant in panel inclusion: agreement
under a larger panel implies agreement under every supplied subpanel. -/
theorem panelEquiv_antitone
    {small large : List Evaluator} {i j : Nat}
    (hsub : ∀ E, E ∈ small → E ∈ large)
    (hlarge : PanelEquiv large i j) : PanelEquiv small i j := by
  intro E hE c hc
  exact hlarge E (hsub E hE) c hc

/-- A represented evaluator-extension event never removes a source
panel member. The statement is algebraic, not temporal. -/
theorem panel_members_preserved_by_extension (cw : CWorld) (E : Evaluator) :
    ∀ A, A ∈ cw.panel → A ∈ (stepC cw (.admitEvaluator E)).panel := by
  intro A hA
  simp only [stepC]
  split
  · exact hA
  · exact List.mem_append_left [E] hA

/-- The joint equivalence of the extended panel refines the source
equivalence. -/
theorem panel_extension_refines_equivalence
    (cw : CWorld) (E : Evaluator) (i j : Nat)
    (hextended : PanelEquiv (stepC cw (.admitEvaluator E)).panel i j) :
    PanelEquiv cw.panel i j :=
  panelEquiv_antitone (panel_members_preserved_by_extension cw E) hextended

/-- For a nonempty source panel, a negative certificate under the
extension was already valid under the source panel. The converse is
not claimed and the fixture below refutes it. -/
theorem certNeg_extension_implies_source
    (cw : CWorld) (E : Evaluator) (i j : Nat)
    (hne : cw.panel ≠ [])
    (hextended : certNegC (stepC cw (.admitEvaluator E)) i j = true) :
    certNegC cw i j = true := by
  change certNegB (stepC cw (.admitEvaluator E)).panel i j = true at hextended
  change certNegB cw.panel i j = true
  rw [certNeg_iff_panelEquiv] at hextended ⊢
  exact ⟨hne, panel_extension_refines_equivalence cw E i j hextended.2⟩

def coarsePanel : List Evaluator := [[[0, 1]], [[0, 1]]]

def separatingEvaluator : Evaluator := [[0]]

def sourcePanelWorld (w : World) : CWorld :=
  ⟨w, coarsePanel⟩

def extendedPanelWorld (w : World) : CWorld :=
  stepC (sourcePanelWorld w) (.admitEvaluator separatingEvaluator)

/-- For every supplied base record, extending the represented panel
changes only the observation apparatus. The same pair loses its
negative certificate while the stored world remains equal. This is a
presentation comparison, not discovery of an intrinsic classification. -/
theorem panel_extension_changes_verdict_not_world (w : World) :
    (extendedPanelWorld w).base = (sourcePanelWorld w).base ∧
      certNegC (sourcePanelWorld w) 0 1 = true ∧
      certNegC (extendedPanelWorld w) 0 1 = false := by
  constructor
  · exact admitEvaluator_base_inert (sourcePanelWorld w) separatingEvaluator
  · simp [extendedPanelWorld, sourcePanelWorld, stepC, coarsePanel,
      separatingEvaluator, certNegC, certNegB, verdictB, sepB]

/-! ## 6. The declared generator witness under two supplied profiles -/

def boolBit : Bool → Nat
  | false => 0
  | true => 1

/-- An injective finite code for the declared depth-one profile. The
code changes representation but adds no observational distinction. -/
def encodeDepthOneProfile (v : Bool × Bool × Bool) : Nat :=
  4 * boolBit v.1 + 2 * boolBit v.2.1 + boolBit v.2.2

theorem encodeDepthOneProfile_injective :
    Function.Injective encodeDepthOneProfile := by
  intro a b h
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp_all [encodeDepthOneProfile, boolBit]

def depthOnePresentation (s : PState) (i : Nat) : Nat :=
  encodeDepthOneProfile (profile1 s i)

theorem depthOnePresentation_eq_iff (s : PState) (i j : Nat) :
    depthOnePresentation s i = depthOnePresentation s j ↔
      profile1 s i = profile1 s j := by
  exact ⟨fun h => encodeDepthOneProfile_injective h,
    fun h => congrArg encodeDepthOneProfile h⟩

def generatorDomain (n : Nat) : List Nat :=
  List.range (n + 1)

/-- On the represented carrier window, the explicitly supplied index
presentation does not factor through the declared depth-one presentation.
The obstruction is the already-proved pair `1,2`. The identity-grade
index comparison is an imported demand; it is not generated by the
depth-one profile. -/
theorem declared_generator_index_comparison_does_not_factor
    (n : Nat) (h : 3 ≤ n) :
    ¬ FactorsOn (generatorDomain n)
      (depthOnePresentation (reflState n)) id := by
  intro hf
  have hfc := (factors_iff_fiberConstant
    (generatorDomain n) (depthOnePresentation (reflState n)) id).mp hf
  have h1 : 1 ∈ generatorDomain n := by
    simp [generatorDomain]
    omega
  have h2 : 2 ∈ generatorDomain n := by
    simp [generatorDomain]
    omega
  have hp : depthOnePresentation (reflState n) 1 =
      depthOnePresentation (reflState n) 2 :=
    (depthOnePresentation_eq_iff (reflState n) 1 2).mpr
      (generation_never_dries n h).2
  have hid := hfc 1 h1 2 h2 hp
  simp at hid

/-- Conditional on the supplied index comparison, the declared generator
is a concrete instance of comparison-forced refinement. Every presentation
that carries both the depth-one profile and that comparison must split a
witnessed old fiber and strictly increase the represented class count. The
theorem selects no repair and does not generate the comparison demand. -/
theorem declared_generator_index_comparison_forces_refinement
    (n : Nat) (h : 3 ≤ n) :
    ∃ x, x ∈ generatorDomain n ∧
      ∃ y, y ∈ generatorDomain n ∧
        depthOnePresentation (reflState n) x =
            depthOnePresentation (reflState n) y ∧
          id x ≠ id y ∧
            ∀ r : Nat → Nat,
              FactorsOn (generatorDomain n) r
                  (depthOnePresentation (reflState n)) →
                FactorsOn (generatorDomain n) r id →
                  r x ≠ r y ∧
                    classCount (generatorDomain n)
                        [depthOnePresentation (reflState n)] <
                      classCount (generatorDomain n) [r] :=
  forced_split_of_factorization_failure
    (generatorDomain n) (depthOnePresentation (reflState n)) id
      (declared_generator_index_comparison_does_not_factor n h)

/-- The existing generator pair is identified by the declared
depth-one profile and separated by the explicitly index-enriched
profile. This reclassifies an existing witness; it neither derives the
profiles nor strengthens the scoped generation theorem. -/
theorem declared_generator_profiles_disagree_at_pair
    (n : Nat) (h : 3 ≤ n) :
    ViewIdentifies (profile1 (reflState n)) 1 2 ∧
      ViewSeparates (profileV (reflState n)) 1 2 := by
  exact ⟨(generation_never_dries n h).2,
    valued_marks_collapse_generation n 1 2 (by omega)⟩

end PresentationRelativity

/-! The readout descent development below is preserved from
`OmegaCodex.ReadoutDescent` at bb86846114079ed53b4d5112833be1181fe3acb0. -/

/-!
# Which readouts descend along which maps: reduction in the Z/N family (DER-12200)

Milestone 2, first slice of the maps test (`dag/derivations/08_spine/milestones/
top_ten_milestones.md`, sub-derivations 1, 2 and 6). Vocabulary from DER-600
(`OmegaCodex.Presentation`).

## Terms (supplied, never derived here)

* A report `q : X → Q` and a readout `r : X → R` on one carrier.
* For the constructive factor, a section `s` of the report on its declared image,
  given as data (as in DER-600's `quotient_coarsest_of_section`).
* The family: carrier `Fin N` with `0 < N`, one context (the step `x ↦ x + 1 mod N`),
  readout `x ↦ x mod d`. The divisibility terms `m ∣ N` (the reduction is a map of the
  family) and `d ∣ N` (the readout belongs to `Z/N`, not to its representatives) are
  stated on each theorem that uses them.

## Derived

* `descends_of_factor`, `not_descends_of_pair`: a factor through the report gives
  descent; one pair with equal report and unequal readout refutes it.
* `factor_of_descends`: with a section as data, a descended readout has the explicit
  factor `r ∘ s`, so `r = (r ∘ s) ∘ q`. Fibre constancy plus a section, no choice.
* `Compression.observe_descends`, `compression_of_descends`: a DER-600 compression is
  exactly a surjective, action-commuting report along which the readout descends,
  given a section.
* `mod_descends_iff`: on `Fin N`, with `m ∣ N` and `d ∣ N`, the readout `x mod d`
  descends along the report `x mod m` iff `d ∣ m`; the refuting pair is `(0, m)`.
* `mod_descends_iff_general`: with no divisibility terms, descent holds iff `d ∣ m` or
  `N ≤ m` (the report is injective). The first run of the maps test found this: every
  off-terms descent with `¬ d ∣ m` had `m = N`.
* `mod_descends_without_dvd_N`: the control for `mod_descends_iff`: at `N = m = 4`, `d = 3`
  the readout descends although `¬ 3 ∣ 4`, so that theorem needs `d ∣ N` (or `m < N`).
* `compression_exists_iff`: with the same terms, some compression of the cyclic
  presentation `(Z/N, step, mod d)` onto `(Z/m, step, mod d)` exists iff `d ∣ m`;
  when `¬ d ∣ m` no carrier map at all is a compression, not only the reduction.

## Not claimed

Anything about number families other than `Z/N` with reduction (Z[ζ_N], Z[√2], Q and
the dyadic tower are owed, OWE-10200), costs beyond the Rust checker's count, or the
working hypothesis that the world is nothing but maps.
-/

namespace OmegaCodex.ReadoutDescent

open OmegaCodex.Presentation

universe u v w

section General

variable {X : Type u} {Q : Type v} {R : Type w}

/-- The readout `r` descends along the report `q`: equal reports force equal readouts. -/
def Descends (q : X → Q) (r : X → R) : Prop :=
  ∀ x y : X, q x = q y → r x = r y

theorem descends_of_factor (q : X → Q) (r : X → R) (rbar : Q → R)
    (h : ∀ x, r x = rbar (q x)) : Descends q r := by
  intro x y hxy
  rw [h x, h y, hxy]

theorem not_descends_of_pair (q : X → Q) (r : X → R) (x y : X)
    (hq : q x = q y) (hr : r x ≠ r y) : ¬ Descends q r :=
  fun h => hr (h x y hq)

/-- With a section `s` of `q` as data, a descended readout factors as `(r ∘ s) ∘ q`. -/
theorem factor_of_descends (q : X → Q) (r : X → R) (s : Q → X)
    (hs : ∀ a, q (s a) = a) (h : Descends q r) : ∀ x, r x = r (s (q x)) := by
  intro x
  exact h x (s (q x)) (hs (q x)).symm

theorem descends_iff_factor (q : X → Q) (r : X → R) (s : Q → X)
    (hs : ∀ a, q (s a) = a) : Descends q r ↔ ∃ rbar : Q → R, ∀ x, r x = rbar (q x) :=
  ⟨fun h => ⟨fun a => r (s a), factor_of_descends q r s hs h⟩,
   fun ⟨rbar, hf⟩ => descends_of_factor q r rbar hf⟩

end General

section Compressions

variable {Context : Type u} {Readout : Type v}

/-- The observer of a compression's source descends along its carrier map. -/
theorem Compression.observe_descends {P : Presentation.{u, v, w} Context Readout}
    {Q : Presentation.{u, v, w} Context Readout} (f : Compression P Q) :
    Descends f.map P.observe :=
  descends_of_factor f.map P.observe Q.observe (fun x => (f.map_observe x).symm)

/-- Conversely: an action-commuting carrier map with a section, along which the observer
descends, is a compression onto the target presentation with observer `P.observe ∘ s`. -/
def compression_of_descends (P : Presentation.{u, v, w} Context Readout) {T : Type w}
    (act : Context → T → T) (g : P.State → T) (s : T → P.State) (hs : ∀ t, g (s t) = t)
    (hact : ∀ c x, g (P.act c x) = act c (g x)) (h : Descends g P.observe) :
    Compression P ⟨T, act, fun t => P.observe (s t)⟩ where
  map := g
  surjective := fun t => ⟨s t, hs t⟩
  map_act := hact
  map_observe := fun x => (factor_of_descends g P.observe s hs h x).symm

end Compressions

section ZmodFamily

/-- Report and readout on `Fin N` by remainders. -/
def modRead (N k : Nat) (x : Fin N) : Nat := x.val % k

theorem mod_descends_of_dvd (N m d : Nat) (hdm : d ∣ m) :
    Descends (modRead N m) (modRead N d) := by
  intro x y hxy
  unfold modRead at *
  rw [← Nat.mod_mod_of_dvd x.val hdm, ← Nat.mod_mod_of_dvd y.val hdm, hxy]

theorem lt_of_dvd_of_not_dvd {N m d : Nat} (hN : 0 < N) (hm : m ∣ N) (hd : d ∣ N)
    (h : ¬ d ∣ m) : m < N := by
  have hle : m ≤ N := Nat.le_of_dvd hN hm
  cases Nat.lt_or_ge m N with
  | inl hlt => exact hlt
  | inr hge =>
    have : m = N := Nat.le_antisymm hle hge
    subst this
    exact absurd hd h

/-- The refuting pair `(0, m)`: equal reports `0 mod m`, readouts `0` and `m mod d ≠ 0`. -/
theorem mod_not_descends (N m d : Nat) (hmN : m < N) (h : ¬ d ∣ m) :
    ¬ Descends (modRead N m) (modRead N d) := by
  apply not_descends_of_pair (modRead N m) (modRead N d) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hmN⟩
    ⟨m, hmN⟩
  · simp [modRead]
  · intro heq
    apply h
    simp [modRead] at heq
    exact Nat.dvd_of_mod_eq_zero heq.symm

theorem mod_descends_iff (N m d : Nat) (hN : 0 < N) (hm : m ∣ N) (hd : d ∣ N) :
    Descends (modRead N m) (modRead N d) ↔ d ∣ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact hdm
    · exact absurd h (mod_not_descends N m d (lt_of_dvd_of_not_dvd hN hm hd hdm) hdm)
  · exact mod_descends_of_dvd N m d

/-- Without divisibility terms: for `0 < m`, the readout `x mod d` descends along the report
`x mod m` on `Fin N` iff `d ∣ m` or the report is injective (`N ≤ m`). Found from the first
run of the maps test, whose off-terms descents all had `m = N`. -/
theorem mod_descends_iff_general (N m d : Nat) :
    Descends (modRead N m) (modRead N d) ↔ d ∣ m ∨ N ≤ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact Or.inl hdm
    · cases Nat.lt_or_ge m N with
      | inl hlt => exact absurd h (mod_not_descends N m d hlt hdm)
      | inr hge => exact Or.inr hge
  · intro h
    cases h with
    | inl hdm => exact mod_descends_of_dvd N m d hdm
    | inr hle =>
      intro x y hxy
      unfold modRead at *
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hle),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hle)] at hxy
      rw [hxy]

/-- Dropping the term `d ∣ N`: the report `x mod 4` on `Fin 4` is injective, so the
readout `x mod 3` descends although `3` does not divide `4`. -/
theorem mod_descends_without_dvd_N :
    Descends (modRead 4 4) (modRead 4 3) ∧ ¬ (3 ∣ 4) := by
  refine ⟨?_, by decide⟩
  intro x y hxy
  have hx := Nat.mod_eq_of_lt x.isLt
  have hy := Nat.mod_eq_of_lt y.isLt
  unfold modRead at *
  rw [hx, hy] at hxy
  rw [hxy]

/-- The cyclic presentation `(Z/N, step, mod d)` with one context. -/
abbrev cyc (N d : Nat) (hN : 0 < N) : Presentation.{0, 0, 0} Unit Nat where
  State := Fin N
  act := fun _ x => ⟨(x.val + 1) % N, Nat.mod_lt _ hN⟩
  observe := fun x => x.val % d

/-- Running `k` steps adds `k` modulo `N`. -/
theorem run_replicate (N d : Nat) (hN : 0 < N) (k : Nat) (x : Fin N) :
    (run (cyc N d hN) (List.replicate k ()) x).val = (x.val + k) % N := by
  induction k generalizing x with
  | zero =>
    show (run (cyc N d hN) [] x).val = (x.val + 0) % N
    rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
    rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show (run (cyc N d hN) (List.replicate k ()) ((cyc N d hN).act () x)).val = _
    rw [ih]
    show ((x.val + 1) % N + k) % N = (x.val + (k + 1)) % N
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-- The reduction `Z/N → Z/m`, a compression when `m ∣ N` and `d ∣ m`. -/
def reduction (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hm : m ∣ N) (hdm : d ∣ m) :
    Compression (cyc N d hN) (cyc m d hm0) where
  map := fun x => ⟨x.val % m, Nat.mod_lt _ hm0⟩
  surjective := fun y =>
    ⟨⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.le_of_dvd hN hm)⟩,
     Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
  map_act := fun _ x => by
    apply Fin.ext
    show (x.val + 1) % N % m = (x.val % m + 1) % m
    rw [Nat.mod_mod_of_dvd _ hm, Nat.mod_add_mod]
  map_observe := fun x => by
    show x.val % m % d = x.val % d
    exact Nat.mod_mod_of_dvd _ hdm

/-- When `¬ d ∣ m` (and `m < N`), no carrier map is a compression: `m` steps return every
point of `Z/m` to itself but move `0` to `m` in `Z/N`, whose readout `m mod d` is not `0`. -/
theorem no_compression (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hmN : m < N)
    (h : ¬ d ∣ m) (f : Compression (cyc N d hN) (cyc m d hm0)) : False := by
  have hrun := Compression.map_run f (List.replicate m ()) ⟨0, hN⟩
  have hP : run (cyc N d hN) (List.replicate m ()) ⟨0, hN⟩ = ⟨m, hmN⟩ := by
    apply Fin.ext
    rw [run_replicate]
    show (0 + m) % N = m
    rw [Nat.zero_add, Nat.mod_eq_of_lt hmN]
  have hQ : run (cyc m d hm0) (List.replicate m ()) (f.map ⟨0, hN⟩) = f.map ⟨0, hN⟩ := by
    apply Fin.ext
    rw [run_replicate]
    show ((f.map ⟨0, hN⟩).val + m) % m = (f.map ⟨0, hN⟩).val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (f.map ⟨0, hN⟩).isLt]
  rw [hP, hQ] at hrun
  have h1 := f.map_observe ⟨m, hmN⟩
  have h0 := f.map_observe ⟨0, hN⟩
  rw [hrun] at h1
  have hm : m % d = 0 % d := h1.symm.trans h0
  apply h
  rw [Nat.zero_mod] at hm
  exact Nat.dvd_of_mod_eq_zero hm

theorem compression_exists_iff (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hm : m ∣ N)
    (hd : d ∣ N) : Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ d ∣ m := by
  constructor
  · intro ⟨f⟩
    by_cases hdm : d ∣ m
    · exact hdm
    · exact (no_compression N m d hN hm0 (lt_of_dvd_of_not_dvd hN hm hd hdm) hdm f).elim
  · intro hdm
    exact ⟨reduction N m d hN hm0 hm hdm⟩

/-- Fixtures: `Z/12`, report mod 4. Readout mod 2 descends; readout mod 3 is refuted by
the pair `(0, 4)`. -/
theorem fixture_twelve_four_two : Descends (modRead 12 4) (modRead 12 2) :=
  mod_descends_of_dvd 12 4 2 ⟨2, rfl⟩

theorem fixture_twelve_four_three :
    modRead 12 4 ⟨0, by decide⟩ = modRead 12 4 ⟨4, by decide⟩ ∧
    modRead 12 3 ⟨0, by decide⟩ ≠ modRead 12 3 ⟨4, by decide⟩ ∧
    ¬ Descends (modRead 12 4) (modRead 12 3) :=
  ⟨by decide, by decide, mod_not_descends 12 4 3 (by decide) (by decide)⟩


/-! ### Existence off the terms (OWE-10201, run 004) -/

/-- `N` steps return every point of `Z/N` to itself, so a compression onto `Z/m` forces
`m ∣ N`: `f 0 + N ≡ f 0 (mod m)`. -/
theorem dvd_of_compression (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m)
    (f : Compression (cyc N d hN) (cyc m d hm0)) : m ∣ N := by
  have hrun := Compression.map_run f (List.replicate N ()) ⟨0, hN⟩
  have hP : run (cyc N d hN) (List.replicate N ()) ⟨0, hN⟩ = ⟨0, hN⟩ := by
    apply Fin.ext
    rw [run_replicate]
    show (0 + N) % N = 0
    rw [Nat.zero_add, Nat.mod_self]
  rw [hP] at hrun
  have hv := congrArg Fin.val hrun
  rw [run_replicate] at hv
  -- hv : (f 0).val = ((f 0).val + N) % m
  have hdiv := Nat.mod_add_div ((f.map ⟨0, hN⟩).val + N) m
  rw [← hv] at hdiv
  exact ⟨((f.map ⟨0, hN⟩).val + N) / m, (Nat.add_left_cancel hdiv).symm⟩

/-- Existence with no divisibility terms: for `0 < N` and `0 < m`, some compression of
`(Z/N, step, mod d)` onto `(Z/m, step, mod d)` exists iff `m ∣ N` and either `d ∣ m` or
`m = N` (the identity). Conjectured from run 002, whose off-terms compressions were all the
identity at `m = N`. -/
theorem compression_exists_iff_general (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) :
    Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ m ∣ N ∧ (d ∣ m ∨ m = N) := by
  constructor
  · intro ⟨f⟩
    have hm := dvd_of_compression N m d hN hm0 f
    refine ⟨hm, ?_⟩
    by_cases hdm : d ∣ m
    · exact Or.inl hdm
    · cases Nat.lt_or_ge m N with
      | inl hlt => exact (no_compression N m d hN hm0 hlt hdm f).elim
      | inr hge => exact Or.inr (Nat.le_antisymm (Nat.le_of_dvd hN hm) hge)
  · intro ⟨hm, h⟩
    cases h with
    | inl hdm => exact ⟨reduction N m d hN hm0 hm hdm⟩
    | inr heq =>
      subst heq
      exact ⟨Compression.refl _⟩

/-- Fixtures from run 002: `Z/6 → Z/4` has no compression for any readout (`4 ∤ 6`), and
`Z/4 → Z/4` with readout `mod 3` has one, the identity, although `3 ∤ 4`. -/
theorem fixture_six_four_none (d : Nat) :
    ¬ Nonempty (Compression (cyc 6 d (by decide)) (cyc 4 d (by decide))) := by
  rw [compression_exists_iff_general]
  intro ⟨h, _⟩
  exact absurd h (by decide)

theorem fixture_four_four_three :
    Nonempty (Compression (cyc 4 3 (by decide)) (cyc 4 3 (by decide))) ∧ ¬ (3 ∣ 4) :=
  ⟨(compression_exists_iff_general 4 4 3 _ _).mpr ⟨Nat.dvd_refl 4, Or.inr rfl⟩, by decide⟩

end ZmodFamily

end OmegaCodex.ReadoutDescent
