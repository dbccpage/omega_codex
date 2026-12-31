import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def InducedJacobianMapProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (γM γM' : T.M → T.M) (uJ uJ' : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T),
    (∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv)) →
    (∀ X, (i (γM' X) : C.Dv) = B.HDiv.push (ka γ⁻¹) (i X : C.Dv)) →
    (∀ X, uJ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (γM X)) → (∀ X, uJ' (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (γM' X)) →
    ZarhinThetaJacobians.IsHeightPairingAdjoint k uJ uJ' ∧ (∀ (n : ℕ) (A A' : T.M), A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → T.ee n (γM A) (γM A') = T.ee n A A') ∧
    ∀ (C₁ : Cv K Ω), C₁.IsCurveModel → ∀ (π : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C₁.Dv),
      HasThetaPullbackDatum C₁ T π a D → HasThetaPullbackDatum C₁ T (uJ ∘ π) (γM a) D

end PadicSections.G.Mv
