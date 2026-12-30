import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Statement
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGalois.ContourResidueClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

abbrev Fr {m : ℕ} (mt : Fin m → Option (Fin m)) : Type := {a // mt a = none}

def MatchingStateIntegrand (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (x : Fr mt → ℂ) : ℂ :=
  (∏ a, ∏ b, if a < b then pfG W 0 (kindOf W c i π mt a, x a) (kindOf W c i π mt b, x b) else 1) *
    (∏ a, wt W c i (kindOf W c i π mt a, x a)) * Φ ((Finset.univ.sort).map fun a => (kindOf W c i π mt a, x a))

def xs {m : ℕ} (S : Finset (Fin m)) (mt : Fin m → Option (Fin m)) (t : Fr mt → ℝ) : Fr mt → ℂ :=
  fun a => ((W.ι i + (if a.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + t a * I

def Box {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) : Set (Fr mt → ℝ) :=
  Set.univ.pi fun a => rng W c i (kindOf W c i π mt a)

abbrev OtherUnmatchedIndex {m : ℕ} {mt : Fin m → Option (Fin m)} (bb : Fr mt) : Type := {a : Fr mt // a ≠ bb}

def ext {m : ℕ} {mt : Fin m → Option (Fin m)} (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) : Fr mt → ℝ :=
  fun a => if h : a = bb then 0 else t ⟨a, h⟩

def Box' {m : ℕ} (π : Fin m → B.Form) {mt : Fin m → Option (Fin m)} (bb : Fr mt) : Set (OtherUnmatchedIndex bb → ℝ) :=
  Set.univ.pi fun a => rng W c i (kindOf W c i π mt a.1)

def gs (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m)) {mt : Fin m → Option (Fin m)}
    (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) : ℂ :=
  MatchingStateIntegrand W c i Φ π mt (Function.update (xs W i S mt (ext bb t)) bb s)

def zc (π π' : B.Form) : ℂ := if h : ∃ z, Couple W c i π π' z then h.choose else 0

def CrossedPoleIndices {m : ℕ} (π : Fin m → B.Form) {mt : Fin m → Option (Fin m)} (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) : Finset (Fr mt) :=
  Finset.univ.filter fun a => (∀ b', mt b' ≠ some a.1) ∧ (∃ z, Couple W c i (π a.1) (π bb.1) z) ∧
    |ext bb t a - (zc W c i (π a.1) (π bb.1)).im| ≤ 3 * W.H c i

def CrossedPoleResidue (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m)) {mt : Fin m → Option (Fin m)}
    (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (a : Fr mt) : ℂ :=
  limUnder (𝓝[≠] (xs W i S mt (ext bb t) a - zc W c i (π a.1) (π bb.1)))
    fun s => (s - (xs W i S mt (ext bb t) a - zc W c i (π a.1) (π bb.1))) * gs W c i Φ π S bb t s

def HorizontalSegmentsTerm (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m)) {mt : Fin m → Option (Fin m)}
    (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) : ℂ :=
  -I * ((∫ x in (W.ι i)..(W.ι i + dl W i), gs W c i Φ π S bb t ((x : ℂ) + ((-(3 * W.H c i) : ℝ) : ℂ) * I)) -
    ∫ x in (W.ι i)..(W.ι i + dl W i), gs W c i Φ π S bb t ((x : ℂ) + ((3 * W.H c i : ℝ) : ℂ) * I))

def Dat (M : Set B.Form) (Φ : List (Ptc B) → ℂ) (b : ℝ) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m))
    {mt : Fin m → Option (Fin m)} (bb : Fr mt) : Prop :=
  Choice W c i M ∧ IsSymmetricBoundedOnStrip W c i Φ b ∧ (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R ∧ IsReachedMatchingState W c i M π S mt ∧
    bb.1 ∉ S ∧ π bb.1 ∈ M

end ArtinGalois.ContourResidueClaims

namespace ArtinGalois.ContourResidueClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims

def Hyp (B : Base) (c : Consts) (W : TowerWithFamilies B) : Prop := SymmetricJointContinuity ∧ W.Ax c ∧ ArtinGalois.MeanValueTheory.BasicEstimatesConjunction ∧ ArtinGalois.MeanValueIntermediateSteps.RectRes ∧ ArtinGalois.MeanValueIntermediateSteps.ChoiceEx

def StateIntegrandIntegrable : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), Hyp B c W → W.EventuallyWithUniformConstant fun i _ => ∀ M, Choice W c i M →
  ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ), IsSymmetricBoundedOnStrip W c i Φ b → ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) →
    ∑ a, B.rank (π a) ≤ c.R → ∀ (S : Finset (Fin m)) (mt : Fin m → Option (Fin m)), IsReachedMatchingState W c i M π S mt →
    IntegrableOn (fun t => MatchingStateIntegrand W c i (fun l => Φ (l.flatMap kindPointMembers)) π mt (xs W i S mt t)) (Box W c i π mt)

def HorizontalEndsBound : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), Hyp B c W → ∀ n : ℕ, W.EventuallyWithUniformConstant fun i K =>
  ∀ (M : Set B.Form) (Φ : List (Ptc B) → ℂ) (b : ℝ) (m : ℕ) (π : Fin m → B.Form) (S : Finset (Fin m))
    (mt : Fin m → Option (Fin m)) (bb : Fr mt), Dat W c i M Φ b π S bb →
    IntegrableOn (HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb) (Box' W c i π bb) ∧
      ∫ t in Box' W c i π bb, ‖HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t‖ ≤ K * W.X i ^ (-(n : ℝ)) * b

def OneVariableLineDifference : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), Hyp B c W → W.EventuallyWithUniformConstant fun i _ =>
  ∀ (M : Set B.Form) (Φ : List (Ptc B) → ℂ) (b : ℝ) (m : ℕ) (π : Fin m → B.Form) (S : Finset (Fin m))
    (mt : Fin m → Option (Fin m)) (bb : Fr mt), Dat W c i M Φ b π S bb →
    ∀ᵐ t ∂(volume.restrict (Box' W c i π bb)),
      (∫ τ in (-(3 * W.H c i))..(3 * W.H c i), gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t (((W.ι i : ℝ) : ℂ) + τ * I)) -
        (∫ τ in (-(3 * W.H c i))..(3 * W.H c i),
          gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t (((W.ι i + dl W i : ℝ) : ℂ) + τ * I)) =
      -(2 * Real.pi : ℂ) * ∑ a ∈ CrossedPoleIndices W c i π bb t, CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a +
        HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t

def PoleResidueDoubleState : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), Hyp B c W → W.EventuallyWithUniformConstant fun i _ =>
  ∀ (M : Set B.Form) (Φ : List (Ptc B) → ℂ) (b : ℝ) (m : ℕ) (π : Fin m → B.Form) (S : Finset (Fin m))
    (mt : Fin m → Option (Fin m)) (bb : Fr mt), Dat W c i M Φ b π S bb →
    ∀ a : Fr mt, (∀ b', mt b' ≠ some a.1) → (∃ z, Couple W c i (π a.1) (π bb.1) z) →
      IntegrableOn (fun t => if a ∈ CrossedPoleIndices W c i π bb t then CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a else 0)
        (Box' W c i π bb) ∧
      ((2 * Real.pi : ℂ) ^ Fintype.card (Fr mt))⁻¹ * (-(2 * Real.pi : ℂ)) *
          ∫ t in Box' W c i π bb, (if a ∈ CrossedPoleIndices W c i π bb t then CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a else 0) =
        Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π (insert bb.1 S) (Function.update mt bb.1 (some a.1))

def LineShiftStepAssembly : Prop := StateIntegrandIntegrable → HorizontalEndsBound → OneVariableLineDifference → PoleResidueDoubleState → SingleLineShiftStep

end ArtinGalois.ContourResidueClaims
