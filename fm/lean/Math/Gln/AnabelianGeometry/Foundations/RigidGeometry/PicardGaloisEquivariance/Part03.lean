import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ClassOfPower
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem primePowerMultiplesShrink_holds : PrimePowerMultiplesShrink := by
  intro l K _ C ρ δ hl hK hρ hδ
  have hs0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hs1 : max ρ 0 < 1 := max_lt hρ zero_lt_one
  have hc0 : 0 ≤ max ‖(l : K)‖ (max ρ 0 ^ (l - 1)) := (norm_nonneg _).trans (le_max_left _ _)
  have hc1 : max ‖(l : K)‖ (max ρ 0 ^ (l - 1)) < 1 :=
    max_lt hK (pow_lt_one₀ hs0 hs1 (by have := hl.one_lt; omega))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hc1
  refine ⟨m, fun g hg => ?_⟩
  induction hg using AddSubgroup.closure_induction with
  | mem g hg0 =>
    obtain ⟨u, ⟨hu1, hu⟩, rfl⟩ := hg0
    by_cases hU : IsUnit u
    · rw [← cl_pow_eq_nsmul_cl C u hU]
      have hb := norm_pow_prime_pow_sub_one_le₅ C l hl (max ρ 0) hs1.le hc1.le u (hu.trans (le_max_left _ _)) m
      have hb2 : ‖u ^ (l ^ m) - 1‖ ≤ max ‖(l : K)‖ (max ρ 0 ^ (l - 1)) ^ m :=
        hb.trans (mul_le_of_le_one_right (pow_nonneg hc0 _) hu1.le)
      refine AddSubgroup.subset_closure ⟨_, ⟨?_, hb2.trans hm.le⟩, rfl⟩
      exact lt_of_le_of_lt (hb.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1.le))) hu1
    · have : C.cl u = 0 := by unfold Ce.cl; rw [dif_neg hU]
      rw [this, smul_zero]; exact zero_mem _
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
end PadicSections.G.LocalCurveModels
