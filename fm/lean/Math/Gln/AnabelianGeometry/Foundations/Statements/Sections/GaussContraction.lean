import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.PointsAtGoodReduction

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingContraction

open TowerReductionStatements PointFromGoodReduction

def IntegralGaussContraction : Prop :=
  ∀ (K : Type) [Field K] (L T : Type) [Field L] [Field T] [Algebra (HE.Cl K) L] [Algebra L T]
    (u : ValuationSubring (HE.Cl K)) (t : L), Transcendental (HE.Cl K) t →
    Algebra.IsAlgebraic (IntermediateField.adjoin (HE.Cl K) {t}) L → Algebra.IsAlgebraic L T →
  ∀ W : ValuationSubring T, GaussL u t (W.comap (algebraMap L T)) →
    (∀ W' : ValuationSubring T, GaussL u t (W'.comap (algebraMap L T)) → W' = W) →
  ∀ V : ValuationSubring T, V.comap ((algebraMap L T).comp (algebraMap (HE.Cl K) L)) = u →
    algebraMap L T t ∈ V →
  ∀ b : T, IntOver ((algebraMap L T).comp (algebraMap (HE.Cl K) L) '' (u : Set (HE.Cl K)) ∪
      {algebraMap L T t}) b →
    W.valuation b < 1 → V.valuation b < 1

end GaussRingContraction
end G
end PadicSections
