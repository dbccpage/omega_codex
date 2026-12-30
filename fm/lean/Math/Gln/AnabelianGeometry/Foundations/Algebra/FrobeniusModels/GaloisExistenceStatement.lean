import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement

noncomputable section

namespace PadicSections
namespace G
namespace ModelConstruction

open HE KummerReductionSourceData TruncatedWittModel Hzk

def GaloisModelExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
  ∀ (ist : Idx X.J X.t) (b : ℕ) (y : K) (Fs : Finset X.k) (th : K), X.h ist = y ^ (p ^ b) →
    IsMonogenicModelData X.k y Fs th → X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    IsGalois (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt → B.IsFunField X.k Kt →
    (∃ tht : Kt, IsMonogenicModelData X.k (algebraMap K Kt y) Fs tht) →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∃ Gu Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X),
    Gu.IsGeometricModel ∧ TrG om X.h (NonUnitPlacesOfTranslates X.k y Fs) Gu ∧ Gt.IsGeometricModel ∧
    ExistsGaloisCoverData X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b ∧ IsGeometricModelInclusion X om Gu Gt

end ModelConstruction
end G
end PadicSections
