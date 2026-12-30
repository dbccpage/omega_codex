import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ActionOnDiscPoints
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem coverFrobeniusOnPoints_of_tiltClassFrobenius (hW1 : W1) (hN : N1) (hF : TiltClassFrobenius) : CoverFrobeniusOnPoints := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  obtain ⟨Fq, hpt, hz⟩ := hF l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  have hq : l ^ (2 * f) ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  let H : AddSubgroup U.C.toCe.Q := AddSubgroup.closure {x | ∃ j y, ‖y‖ < 1 ∧ x = U.C.toCe.cl (U.C.pt j y)}
  have hHG : H ≤ U.C.toCe.G 1 := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨j, y, hy, rfl⟩
    have hU : U1 (U.C.pt j y) := principalUnit_pt U.C j hy
    exact AddSubgroup.subset_closure ⟨_, ⟨hU, hU.le⟩, rfl⟩
  have hHF : H ≤ H.comap Fq := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨j, y, hy, rfl⟩
    have hyq : ‖y ^ l ^ (2 * f)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hq
    show Fq _ ∈ H
    rw [hpt j y hy]
    exact AddSubgroup.subset_closure ⟨j, _, hyq, rfl⟩
  refine ⟨Fq, fun g hg => hHG (hHF (classes_le_closure_point_classes hW1 hN U.C hg)), hpt, fun z n => hz z n⟩
end PadicSections.G.LocalCurveModels
