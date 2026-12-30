import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteCurveProPGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter
def ActionsAgreeNearOne {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {M : IntermediateField (PadicAlgCl p) Ω}
    (J : Set Q) (ι : κ →+* PadicAlgCl p) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ)) (O : Subgroup Q) : Prop := ∃ (S : Finset Ω) (U : OpenSubgroup E), ∀ γ : RingAut Ω, ∀ e ∈ U, (∀ z ∈ S, γ z = z) → ExtendsImageOnConstants ι π γ e →
  ActsByRelation h γ fun a b => ∀ c ∈ AbsoluteGenusZero.PadicComplexHoms p {y : O | y.1 ∈ J}, ∀ y z z' : O, a = y → b = z → j z' = e * j y * e⁻¹ → c z = c z'
def FieldMapsAct : Prop := ForAllOpenCurves fun p _ Ω Q _ _ _ _ _ M _ _ h 𝓘 => ∃ T : Finset Ω, (∀ z ∈ T, z ∈ M) ∧ ∀ (γ : RingAut Ω) (g : RingAut (PadicAlgCl p)), (∀ z ∈ T, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) →
  ∃ α : MulAut Q, Continuous α ∧ ActsByRelation h γ (α · = ·) ∧ ∀ y, α y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘
def W0 : Prop := ForAllOpenCurves fun p _ Ω Q _ _ _ _ _ _ _ _ h 𝓘 => ∀ [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] (O : OpenSubgroup Q), ∀ ψ ∈ SurfaceActionLimitTower.HodgeTateWeightZeroPart p h O.toSubgroup, ∀ y, y.1 ∈ ⋃₀ 𝓘 → ψ y = 0
def Q1 : Prop := ForAllCurveExtensions fun _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => (∃ᶠ a in atTop, ∃ l : LayerWithFilledCusps h, l.HasMarkedFilledCusps 𝓘 a ∧ l.FilledLayerCondition ι j π) → ∀ O : OpenSubgroup Q, ActionsAgreeNearOne (⋃₀ 𝓘) ι h j π O.toSubgroup
def Q2 : Prop := ForAllCurveExtensions fun _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => Nonempty (LayerWithFilledCusps h) → (∀ O : OpenSubgroup Q, ActionsAgreeNearOne (⋃₀ 𝓘) ι h j π O.toSubgroup) → GeometricExtensionCompatibility ι h j π
def OfQ : Prop := (FieldMapsAct → Q1) ∧ (HyperbolicCurves.NonabelianMapGeometricIff → CuspFillingLemma → HomologyModPRigidity → FieldMapsAct → W0 → Q2)
theorem filledCuspLemma_of_lemmas (q1 : Q1) (q2 : Q2) : FilledCuspLemma := fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo me =>
  q2 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo (me.exists.elim fun _ o => o.nonempty) (q1 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo me)
end ProPGrothendieck.CurveTowers.A
