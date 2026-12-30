import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.LocusZeroCriterion

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def LcZ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ x y : T.M, ZarhinThetaJacobians.cl T y ∈ Lc k T x ↔
    ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield (k0 K k Ω) A → f ∈ T.Sec (k0 K k Ω) n A →
      f x = 0 → f y = 0

end PadicSections.G.LocusZeroCriterion
