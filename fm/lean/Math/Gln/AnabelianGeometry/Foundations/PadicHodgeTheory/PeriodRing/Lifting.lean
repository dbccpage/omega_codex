import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeometricSeriesNorms
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem exists_sharp_eq_of_tilt {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
    {θ₀ : WittVector l O →+* ℂ_[l]} (hT : IsTiltOf O sh θ₀) (a : ℂ_[l]) : ∃ b : B, sh b = a := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  let ξ : ℕ → ℂ_[l] := fun n => Nat.rec a (fun _ x => (IsAlgClosed.exists_pow_nat_eq x hl).choose) n
  have hξ : ∀ n, ξ (n + 1) ^ l = ξ n := fun n => (IsAlgClosed.exists_pow_nat_eq (ξ n) hl).choose_spec
  obtain ⟨b, hb, -⟩ := hT.sys ξ hξ
  exact ⟨b, hb 0 b (by simp)⟩

theorem B4s_of : B4s := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
  have hρ1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have hρ0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr hϖc
  refine ⟨?_, fun z => ?_⟩
  · obtain ⟨b, hb⟩ := exists_sharp_eq_of_tilt hT (ϖ : ℂ_[l])
    have hbO : b ∈ O := by rw [hT.mem, hb]; exact hρ1.le
    exact ⟨⟨b, hbO⟩, hb⟩
  by_cases hz : z = 0
  · exact ⟨0, by rw [map_zero, hz], by rw [norm_zero, mul_zero, hz, norm_zero]⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hzn (one_lt_inv₀ hρ0 |>.mpr hρ1)
  set j : ℤ := -n - 1
  have hj1 : ‖(ϖ : ℂ_[l])‖ ^ (j + 1) < ‖z‖ := by
    have : ‖(ϖ : ℂ_[l])‖ ^ (j + 1) = ‖(ϖ : ℂ_[l])‖⁻¹ ^ n := by
      rw [_root_.inv_zpow', show j + 1 = -n by ring]
    rw [this]; exact hn1
  have hj2 : ‖z‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ j := by
    have : ‖(ϖ : ℂ_[l])‖ ^ j = ‖(ϖ : ℂ_[l])‖⁻¹ ^ (n + 1) := by
      rw [_root_.inv_zpow', show j = -(n + 1) by ring]
    rw [this]; exact hn2
  have hpj : ((ϖ ^ j : k.1) : ℂ_[l]) = (ϖ : ℂ_[l]) ^ j := by rfl
  have hpj0 : (ϖ : ℂ_[l]) ^ j ≠ 0 := zpow_ne_zero _ hϖc
  obtain ⟨b, hb⟩ := exists_sharp_eq_of_tilt hT (z / (ϖ : ℂ_[l]) ^ j)
  have hzq : ‖z / (ϖ : ℂ_[l]) ^ j‖ ≤ 1 := by
    rw [norm_div, norm_zpow, div_le_one (zpow_pos hρ0 _)]; exact hj2
  have hbO : b ∈ O := by rw [hT.mem, hb]; exact hzq
  refine ⟨D.al (ϖ ^ j) * (te ⟨b, hbO⟩ : R), ?_, ?_⟩
  · rw [map_mul, hB.2.1, (hB.1 _).2, hpj]
    change (ϖ : ℂ_[l]) ^ j * sh b = z
    rw [hb, mul_div_cancel₀ _ hpj0]
  · rw [(D.nr _).1, hpj, norm_zpow]
    calc ‖(ϖ : ℂ_[l])‖ * (‖(ϖ : ℂ_[l])‖ ^ j * ‖((te ⟨b, hbO⟩ : D.A) : R)‖)
        ≤ ‖(ϖ : ℂ_[l])‖ * (‖(ϖ : ℂ_[l])‖ ^ j * 1) := by
          gcongr; exact bmaxPeriodRing_norm_coe_le_one D _
      _ = ‖(ϖ : ℂ_[l])‖ ^ (j + 1) := by rw [mul_one, zpow_add_one₀ hρ0.ne', mul_comm]
      _ ≤ ‖z‖ := hj1.le
end PadicSections.G.HilbertFormsHodgeTate
