import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.CorrespondenceStatement

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def CorrespondenceGivesMap : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra k F] [Algebra k F'] (M : CurveModelData k Ω F) (M' : CurveModelData k Ω F'),
    M.ok → M'.ok →
  ∀ (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)), M.C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k M.C.g →
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : M'.C.Frm) (d' : M'.C.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω M'.C.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω M'.C.F)), M'.C.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' → T'.IsThetaVariety p k M'.C.g →
  ∀ (E : Type) [Field E] [Algebra k E], B.IsFunField k E → ∀ (a : F →ₐ[k] E) (b : F' →ₐ[k] E),
  ∃ w ∈ ZarhinThetaJacobians.Hom k T T', ∀ (D : B.HDiv k F) (D₁ : B.HDiv k E) (D'' : B.HDiv k F') (X : T.M),
    ZarhinThetaJacobians.IsDivisorPullback₂ a D D₁ → ZarhinThetaJacobians.IsDivisorPushforward b D₁ D'' → (i X : M.C.Dv) = M.md D →
    ∃ X' : T'.M, (i' X' : M'.C.Dv) = M'.md D'' ∧ w (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T' X'

end PadicSections.G.CorrespondenceStatement
