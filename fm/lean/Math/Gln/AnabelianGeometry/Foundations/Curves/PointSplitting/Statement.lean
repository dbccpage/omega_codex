import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

def PtSplit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, ∀ (y : K) (Fs : Finset X.k) (th : K), IsMonogenicModelData X.k y Fs th → X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k y Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∃ a : ValuationSubring K → Idx X.J X.t → X.k, (∀ v ∈ NonUnitPlacesOfTranslates X.k y Fs \ X.S, ∀ i, a v i ≠ 0) ∧
    ∀ n, 1 ≤ n → ∀ x : Idx X.J X.t → ℕ,
      sm (K := K) X.k om X.S (qq X ^ n) 1 (∏ i, X.h i ^ x i) =
        sm (K := K) X.k om (NonUnitPlacesOfTranslates X.k y Fs) (qq X ^ n) 1 (∏ i, X.h i ^ x i) +
          ∑ᶠ v ∈ NonUnitPlacesOfTranslates X.k y Fs \ X.S, om.om (algebraMap X.k (AlgebraicClosure X.k) (∏ i, a v i ^ x i))

end Hzk
end G
end PadicSections
