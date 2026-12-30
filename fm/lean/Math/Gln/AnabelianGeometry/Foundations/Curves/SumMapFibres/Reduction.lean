import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def InfiniteFibreCase : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C C' : Cv K Ω, C.IsCurveModel → C'.IsCurveModel → ∀ (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    Mor k C T π → Mor k C' T π' → I1 k C T π → I1 k C' T π' → SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) →
    2 ≤ C.g → ¬ HasFiniteMultipleSumFibres C' C T π' π → AgreeUpToSignAndTranslation k T π π'

def FibreConditionFailsCase : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C C' : Cv K Ω, C.IsCurveModel → C'.IsCurveModel → ∀ (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    Mor k C T π → Mor k C' T π' → I1 k C T π → I1 k C' T π' → SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) →
    2 ≤ C.g → ¬ SumMapGenericallyInjective C' C (k0 K k Ω) T π' π → AgreeUpToSignAndTranslation k T π π'

theorem fibreCases_glue (hA : InfiniteFibreCase) (hB : FibreConditionFailsCase) : E6 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C C' hC hC' π π' hM hM' hI hI' hO hg hn
  by_cases hO' : SumMapGenericallyInjective C' C (k0 K k Ω) T π' π
  · exact hA p K k Ω hp hU h T hT C C' hC hC' π π' hM hM' hI hI' hO hg (fun hF => hn ⟨hO', hF⟩)
  · exact hB p K k Ω hp hU h T hT C C' hC hC' π π' hM hM' hI hI' hO hg hO'

end PadicSections.G.Mv
