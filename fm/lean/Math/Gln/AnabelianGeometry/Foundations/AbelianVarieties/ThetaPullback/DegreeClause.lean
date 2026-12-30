import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ThetaPullbackDegreeClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), HasThetaPullbackDatum C T π a D → B.HDiv.deg D = 0

end PadicSections.G.Mv
