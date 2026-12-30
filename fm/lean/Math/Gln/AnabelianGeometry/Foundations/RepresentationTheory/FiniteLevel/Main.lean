import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.LevelImage
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.ContinuousStatement
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.WittArtinianReduction
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.WittVectorIntegrality
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Main

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem continuousCornerLevelCondition_of (h1 : R1) : ContinuousCornerLevelCondition := by
  intro p _ K _ X _ hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt PP _ la hla iom G _ _ ac ch hsym hblm
    D hD hc1 hc2 hc3 n hn E' _ hE'K
  have hWk := wittRing_finite_free h1 X hX om
  have hk : IsLocalIntegralPadicSubring (TeichmullerWittSubring X.k om (qq X)) :=
    ⟨fun x => WittIntegralReciprocalRoots.wittVectorsIntegral_holds p X.k om (qq X) x x.2, hWk.2.2.2⟩
  have h0 : IsLocalIntegralPadicSubring W0 := ⟨fun x => WittIntegralReciprocalRoots.wittVectorsIntegral_holds p X.k om (qq X) x (hW.1 x.2), hW.2.2.2⟩
  have hq : 2 ≤ qq X := by
    have : Finite X.k := hX.1
    exact Finite.one_lt_card (α := X.k)
  have hI : ∀ κ, ∃ Iκ : Set (G → Fin n → WittRingOfSource X om),
      (∀ i ∈ Iκ, ∀ x ∈ N0M D.Rt, ∃ e ∈ E', ∃ z : Fin n → Fin D.r → WittRingOfSource X om,
          repSumAction D.ρ i x = e + (p : WittRingOfSource X om) ^ κ • z) ∧
      ∀ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) G),
          (∀ i ∈ Iκ, ∀ c, ∃ z : MonoidAlgebra (WittRingOfSource X om) G, ph.mulVec (monoidAlgebraVector i) c = (p : WittRingOfSource X om) ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin n → Fin D.r → WittRingOfSource X om, monoidAlgebraMatrixAction D.ρ ph m = (p : WittRingOfSource X om) ^ κ₁ • z := by
    intro κ
    rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · refine ⟨∅, fun i hi => absurd hi (Set.notMem_empty i), fun κ₁ hκ₁ ph _ m _ => ⟨monoidAlgebraMatrixAction D.ρ ph m, ?_⟩⟩
      have : κ₁ = 0 := by omega
      subst this
      simp
    · exact levelImageSubmodule_stable D hD hMd hMu hMt hMv hk h0 hc1 hc2 hc3 hq hsym hblm hn E' hE'K κ hκ
  choose I hI1 hI2 using hI
  exact ⟨I, hI1, hI2⟩

theorem continuousCornerLevelCondition_holds : ContinuousCornerLevelCondition := continuousCornerLevelCondition_of R1_holds

end Hzk
end G
end PadicSections
