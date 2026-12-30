import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def FormHasUniformizers : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ V : C.CurvePlace₂, ∃ t ∈ C.F₀, t ∈ V.1 ∧ B.IsUnif V (t - algebraMap Ω C.F (C.vl V t))

def FormSeparatesPlaces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ V W : C.CurvePlace₂, (∀ f ∈ C.F₀, f ∈ W.1 → f ∈ V.1 ∧ C.vl V f = C.vl W f) → V = W

def NoFunctionOfDegreeOne : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ V W : C.CurvePlace₂, C.pnt V - C.pnt W ∈ B.Prin Ω C.F → V = W

def LocalRingIsLocalizationOfSpan : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (V : C.CurvePlace₂), ∀ h ∈ V.1, ∃ b c : C.F,
      b ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ∧
      c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ∧ C.vl V c = 1 ∧ h * c = b

theorem gn_of_formHasUniformizers_of_formSeparatesPlaces (hA : FormHasUniformizers) (hB : FormSeparatesPlaces) (hC : NoFunctionOfDegreeOne)
    (hD : LocalRingIsLocalizationOfSpan) : PlaceDivisorTowerClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd
  exact ⟨hA p K k Ω hp hU C hmd, hB p K k Ω hp hU C hmd, hC p K k Ω hp hU C hmd,
    hD p K k Ω hp hU C hmd⟩

end PadicSections.G.ThetaVarieties
