import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.WordCharacter
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

def DigitWordLemmaFieldPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (ist : Idx X.J X.t), ((∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0)) →
  ∀ (b : ℕ) (y : K) (Fs : Finset X.k) (th : K), X.h ist = y ^ (p ^ b) → IsMonogenicModelData X.k y Fs th →
    X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    IsGalois (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt → B.IsFunField X.k Kt →
    (∃ tht : Kt, IsMonogenicModelData X.k (algebraMap K Kt y) Fs tht) →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∀ Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X), Gt.IsGeometricModel →
    ExistsGaloisCoverData X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b →
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ac : ∀ κ, G →* (Gt.toModel.A κ ≃ₗ[Wkk X om κ] Gt.toModel.A κ))
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ), Sym (qq X) Gt.toModel G ac ch ∧ SymmetricModelLevelStatement X om Gt.toModel G ac ch (Slj X j) j

def TraceFormulaDifference : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
  ∀ (y : K) (Fs : Finset X.k) (th : K), IsMonogenicModelData X.k y Fs th → X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∀ Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
  ∀ Gu : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X), Gu.IsGeometricModel →
    ModelConstruction.TrG om X.h (NonUnitPlacesOfTranslates X.k y Fs) Gu → TrDiff (qq X) Md Gu.toModel

def DigitWordLemmaModelPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)), WRing X om W0 → Mv.IsNonemptyWordModel → TgtV Mv →
  ∀ Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → Mu.IsNonemptyWordModel → Mt.IsNonemptyWordModel →
    TrDiff (qq X) Md Mu → IoM Mu Mt →
  ∀ (G : Type) [Group G] [Fintype G] (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ))
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ), Sym (qq X) Mt G ac ch → SymmetricModelLevelStatement X om Mt G ac ch (Slj X j) j →
    LetterConditionOnModels Md Mv (Slj X j) j

def InclusionInducesModelMap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, ∀ Gu Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X),
    Gu.IsGeometricModel → Gt.IsGeometricModel → IsGeometricModelInclusion X om Gu Gt → IoM Gu.toModel Gt.toModel

def WittQuotientArtinian : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ κ, IsArtinianRing (Wkk X om κ)

def TwoLeBaseFieldCard : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → 2 ≤ qq X

theorem digitWordLemmaGaloisCover_of (hA : DigitWordLemmaFieldPart) (hT : TraceFormulaDifference) (hB : DigitWordLemmaModelPart) (hI : InclusionInducesModelMap) (hG : HzMdG.GeoAx) (hW : WittQuotientArtinian)
    (hQ : TwoLeBaseFieldCard) : DigitWordLemmaGaloisCover := by
  intro p _ K _ X _ hX om hom j ist hist b y Fs th hy hMD hS Kt hfd hgal hff htht hres Md hMd hTr
    Gu Gt hGu hTrG hGt hGal hIo W0 Mv hW0 hMv hTgt
  obtain ⟨G, _, _, ac, ch, hsym, hblm⟩ :=
    hA p K X hX om hom j ist hist b y Fs th hy hMD hS Kt hfd hgal hff htht hres Gt hGt hGal
  have hart := hW p K X hX om hom
  have hq := hQ p K X hX
  exact hB p K X hX om hom j W0 Mv hW0 hMv hTgt Md Gu.toModel Gt.toModel hMd
    (hG _ _ _ _ Gu hq hart hGu) (hG _ _ _ _ Gt hq hart hGt)
    (hT p K X hX om hom y Fs th hMD hS Kt hfd hres Md hMd hTr Gu hGu hTrG)
    (hI p K X hX om Gu Gt hGu hGt hIo) G ac ch hsym hblm

end Hzk
end G
end PadicSections
