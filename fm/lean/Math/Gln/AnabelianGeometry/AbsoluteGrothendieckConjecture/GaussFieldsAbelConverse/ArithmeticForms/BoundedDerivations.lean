import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem ho_D_smul (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (i : Fin S.g) {c a : CC} (hc : c ∈ S.C') (ha : a ∈ S.FF) : D i (c * a) = c * D i a := by
  have hcF : c ∈ S.FF := coe_FF0_subset_FF S (C'_le_FF0 S hc)
  rw [(hD i).2.2.1 c hcF a ha, (hD i).2.2.2.1 c hc, mul_zero, add_zero]

theorem ho_D_lip (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (i : Fin S.g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ S.FF0, ‖D i a‖ ≤ M * ‖a‖ := by
  obtain ⟨M0, hM0⟩ := (hD i).2.2.2.2.2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpi : ‖(p : CC)⁻¹‖ = p := by rw [norm_inv, S.norm_p, inv_inv]
  have hpiC : (p : CC)⁻¹ ∈ S.C' := inv_mem (natCast_mem _ p)
  refine ⟨p * max M0 0, mul_nonneg (by linarith) (le_max_right _ _), fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · have h0 : D i 0 = 0 := by
      have h := (hD i).2.1 0 (zero_mem _) 0 (zero_mem _)
      rw [add_zero] at h
      linear_combination -h
    rw [ha0, h0, norm_zero, mul_zero]
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hpos hp1
  set c : CC := ((p : CC)⁻¹) ^ (n + 1) with hc
  have hcC : c ∈ S.C' := zpow_mem hpiC _
  have hcn : ‖c‖ = (p : ℝ) ^ (n + 1) := by rw [hc, norm_zpow, hpi]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact (zpow_pos (by linarith) _).ne' hcn.symm
  have hb : a / c ∈ S.FF0 := div_mem ha (C'_le_FF0 S hcC)
  have hb1 : ‖a / c‖ ≤ 1 := by
    rw [norm_div, hcn, div_le_one (zpow_pos (by linarith) _)]
    exact hn2
  have hbF : a / c ∈ S.FF := coe_FF0_subset_FF S hb
  have hca : a = c * (a / c) := by field_simp
  have hDa : D i a = c * D i (a / c) := by
    conv_lhs => rw [hca]
    exact ho_D_smul S hD i hcC hbF
  rw [hDa, norm_mul, hcn]
  have h1 : ‖D i (a / c)‖ ≤ max M0 0 := (hM0 _ hb hb1).trans (le_max_left _ _)
  have h2 : (p : ℝ) ^ (n + 1) ≤ p * ‖a‖ := by
    rw [zpow_add_one₀ (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_left hn1.le (by linarith)
  calc (p : ℝ) ^ (n + 1) * ‖D i (a / c)‖ ≤ (p * ‖a‖) * max M0 0 :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = p * max M0 0 * ‖a‖ := by ring

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
