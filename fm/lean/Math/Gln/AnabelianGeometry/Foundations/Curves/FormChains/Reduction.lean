import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.GeneratorsAndDependence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def Gen : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∃ J : Finset C.F,
      Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) ∧
      ∀ x ∈ J, ∀ i, x ∈ F i

def Dep : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∀ x y : C.F, (∀ i, x ∈ F i) → (∀ i, y ∈ F i) → ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]

theorem ue_of_gen_dep (hG : Gen) (hD : Dep) : CurveFormAuxiliaryB := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm hM
  obtain ⟨J, hJ, hJF⟩ := hG p k Ω hp hU C hC hg L hL hA F hF hFm
  obtain ⟨x, hx, y, hy, hxy⟩ := hM J hJ
  exact hD p k Ω hp hU C hC L hL hA F hFm x y (hJF x hx) (hJF y hy) hxy

end PadicSections.G.GeneratorsAndDependence
