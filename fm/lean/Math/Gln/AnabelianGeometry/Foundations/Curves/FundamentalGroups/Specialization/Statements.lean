import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SectionStatements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S3SpecCut

def Gauss {Om F : Type} [Field Om] [Field F] [Algebra Om F] {f : Om[X]} (O : ValuationSubring Om)
    (C : KCurve Om F f) (Vet : ValuationSubring F) : Prop :=
  (∀ c : Om, algebraMap Om F c ∈ Vet ↔ c ∈ O) ∧ C.x ∈ Vet ∧ C.y ∈ Vet ∧
    ∀ P : O[X], (∃ i, IsUnit (P.coeff i)) →
      Vet.valuation (aeval C.x (P.map (algebraMap O Om))) = 1

def LocHyp (p g : ℕ) {L Om F : Type} (E : Type) [Field L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]) : Prop :=
  SmoothCurveCharZeroSetting E p g C ∧ Algebra.IsAlgebraic L Om ∧ O ≠ ⊤ ∧
    fO.map (algebraMap O Om) = fL.map (algebraMap L Om) ∧ HasHyperellipticGoodReduction O fO g ∧
    IsUnit ((6 * p : ℕ) : O)

def GaussValuationRingExists : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∃ Vet : ValuationSubring F, Gauss O C Vet

def GaussValuationRingUnique : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∀ V₁ V₂ : ValuationSubring F, Gauss O C V₁ → Gauss O C V₂ → V₁ = V₂

def ExtensionExists : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (V : ValuationSubring K),
    ∃ U : ValuationSubring N, U.comap (algebraMap K N) = V

def GaussRingUniqueExtensionToProPCover : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∀ Vet : ValuationSubring F, Gauss O C Vet →
    ∀ U₁ U₂ : ValuationSubring (S3M Om F E p),
      U₁.comap (algebraMap F (S3M Om F E p)) = Vet →
      U₂.comap (algebraMap F (S3M Om F E p)) = Vet → U₁ = U₂

def FaithfulOnResidueField : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∀ Vet : ValuationSubring F, Gauss O C Vet →
    ∀ U : ValuationSubring (S3M Om F E p), U.comap (algebraMap F (S3M Om F E p)) = Vet →
    ∀ φ : MaximalProPGaloisGroup Om F E p, (∀ m ∈ U, U.valuation (φ m - m) < 1) → φ = 1

def ResidueDiscsSplit : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∀ Vet : ValuationSubring F, Gauss O C Vet →
    ∀ (a₀ b₀ : L) (V₀ : B.HPlace Om F), C.IsFirstChartPoint V₀ (algebraMap L Om a₀) (algebraMap L Om b₀) →
    ∃ sD : (Om ≃ₐ[L] Om) → (S3M Om F E p ≃+* S3M Om F E p),
      (∀ γ ∈ ConstantsDecompositionGroup (L := L) O, S3Lifts C p γ.toRingEquiv (sD γ)) ∧
      (∀ γ ∈ ConstantsInertiaGroup (L := L) O, ∀ U : ValuationSubring (S3M Om F E p),
        U.comap (algebraMap F (S3M Om F E p)) = Vet → ∀ m ∈ U, U.valuation (sD γ m - m) < 1) ∧
      ∀ (a b : L) (V : B.HPlace Om F), C.IsFirstChartPoint V (algebraMap L Om a) (algebraMap L Om b) →
        S3SameRes O g (algebraMap L Om a₀) (algebraMap L Om b₀) (algebraMap L Om a)
          (algebraMap L Om b) →
        ∃ W ∈ S3Above (E := E) p V, ∀ γ ∈ ConstantsDecompositionGroup (L := L) O, S3Fixes (sD γ) W

def SectionsConjugateOfDiscsSplit : Prop := SimplyTransitiveOnPlacesAbove → SectionThroughPlaceUnique → ResidueDiscsSplit → SectionsConjugateOfSameResidue

def InertiaActionOfGaussRing : Prop :=
  SimplyTransitiveOnPlacesAbove → SectionThroughPlaceUnique → GaussValuationRingExists → ExtensionExists → GaussRingUniqueExtensionToProPCover → FaithfulOnResidueField → ResidueDiscsSplit →
    InertiaActionAtGoodReduction

end S3SpecCut
end K
end PadicSections

end
