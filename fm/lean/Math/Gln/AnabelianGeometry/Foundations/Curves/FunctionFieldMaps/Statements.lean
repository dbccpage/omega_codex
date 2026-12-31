import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.CurveMapOnPlacesParts

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def FunctionFieldMapsFinite : Prop :=
  ∀ (Ω F E : Type) [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E],
    B.IsFunField Ω F → B.IsFunField Ω E → ∀ j : F →ₐ[Ω] E, (j : F →+* E).Finite

def PlaceBelowExists : Prop :=
  ∀ (Ω F E : Type) [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E],
    B.IsFunField Ω F → B.IsFunField Ω E → ∀ (j : F →ₐ[Ω] E) (W : B.HPlace Ω E),
      ∃ V : B.HPlace Ω F, V.1 = W.1.comap (j : F →+* E)

def Fix : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ f : C.F,
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → (C.lift σ).σ f = f) → f ∈ C.FunctionSubfieldOver (k0 K k Ω)

def Red : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C C₁ : Cv K Ω, C.IsCurveModel → C₁.IsCurveModel →
  ∀ j : C.F →ₐ[Ω] C₁.F, CommutesWithGaloisLifts k C C₁ j →
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u₁ : ValuationSubring C₁.F) (rd₁ : u₁ →+* C₁.F) (rp₁ : C₁.CurvePlace₂ → C₁.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C₁.IsCurveReductionAlong (k0 K k Ω) s u₁ rd₁ rp₁ →
      ∀ W : C₁.CurvePlace₂, und j (rp₁ W) = rp (und j W)

end PadicSections.G.CurveMapOnPlacesParts
