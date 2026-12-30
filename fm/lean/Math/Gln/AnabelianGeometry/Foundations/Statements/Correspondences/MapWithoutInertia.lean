import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences

def MapWithoutInertiaClause {K : Type} [Field K] (p l : ℕ) (om : HE.GK K →* RingAut (TT p l K)) : Prop :=
  (∀ t : TT p l K, IsOpen {g : HE.GK K | om g t = t}) ∧ 
  (∀ g, om g (algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) = algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) ∧
  (∀ (g : HE.GK K) (c c' : kF (K := K) p), g (c : HE.Cl K) = (c' : HE.Cl K) →
    om g (algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c)) = algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c'))
def CaseWithoutFiniteSet : Prop := ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
  IsFunField ka K → ∀ (om : HE.GK K →* RingAut (TT p l K)), MapWithoutInertiaClause p l om →
    (∀ g : HE.GK K, (∀ c ∈ HE.kSet (K := K) p, g c = c) → om g = 1) ∨
    (∃ W : ValuationSubring (TT p l K), (∃ V ∈ Tri (kF (K := K) p), W.comap (algebraMap (RatFunc (kF (K := K) p)) (TT p l K)) = V.1) ∧ ∀ g t, om g t ∈ W ↔ t ∈ W) ∨
    ∃ pi : TT p l K →+* HE.Cl K, ∀ (g : HE.GK K) (t : TT p l K), pi (om g t) = g (pi t)

end TripodCharacterSums
end G
end PadicSections
