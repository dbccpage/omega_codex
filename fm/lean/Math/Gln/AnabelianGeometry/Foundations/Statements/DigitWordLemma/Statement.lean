import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.GaloisData

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

def DigitWordLemmaGaloisCover : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (ist : Idx X.J X.t), ((∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0)) →
  ∀ (b : ℕ) (y : K) (Fs : Finset X.k) (th : K), X.h ist = y ^ (p ^ b) → IsMonogenicModelData X.k y Fs th →
    X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    IsGalois (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt → B.IsFunField X.k Kt →
    (∃ tht : Kt, IsMonogenicModelData X.k (algebraMap K Kt y) Fs tht) →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∀ Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
  ∀ Gu Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X),
    Gu.IsGeometricModel → ModelConstruction.TrG om X.h (NonUnitPlacesOfTranslates X.k y Fs) Gu → Gt.IsGeometricModel →
    ExistsGaloisCoverData X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b →
    IsGeometricModelInclusion X om Gu Gt →
  ∀ (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)),
    WRing X om W0 → Mv.IsNonemptyWordModel → TgtV Mv → LetterConditionOnModels Md Mv (Slj X j) j


end Hzk
end G
end PadicSections
