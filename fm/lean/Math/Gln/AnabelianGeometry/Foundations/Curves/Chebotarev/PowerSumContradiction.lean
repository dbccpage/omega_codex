import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.RealPowerSequence

open Filter Topology

namespace PadicSections
namespace G
namespace UnitDiscPowerSums

open PadicSections.G.PowerSumRecurrence PadicSections.G.UnitCirclePowerSums

theorem power_sum_unit_disc_contradiction (w : Multiset ℂ) (ρ r : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hr0 : 0 ≤ r)
    (hr : r < 1) (hw : ∀ u ∈ w, ‖u‖ ≤ 1) (hex : ∃ u ∈ w, ‖u‖ = 1)
    (hRe : ∀ d : ℕ, 1 ≤ d → ((w.map fun u => u ^ d).sum).re ≤ ρ ^ d + r ^ d)
    (hIm : ∀ d : ℕ, 1 ≤ d → ((w.map fun u => u ^ d).sum).im = 0)
    (hρ1 : ρ = 1 → ∀ u ∈ w, u ≠ 1 ∧ u ≠ -1) : False := by
  classical
  set D := w.filter (fun u => ‖u‖ = 1) with hD
  set O := w.filter (fun u => ¬ ‖u‖ = 1) with hO
  have hsplit : ∀ d : ℕ, (w.map fun u => u ^ d).sum =
      (D.map fun u => u ^ d).sum + (O.map fun u => u ^ d).sum := by
    intro d
    conv_lhs => rw [← Multiset.filter_add_not (fun u => ‖u‖ = 1) w]
    rw [Multiset.map_add, Multiset.sum_add]
  have hOn : ∀ c ∈ O, ‖c‖ < 1 := by
    intro c hc
    rw [hO, Multiset.mem_filter] at hc
    exact lt_of_le_of_ne (hw c hc.1) hc.2
  have hDn : ∀ u ∈ D, ‖u‖ = 1 := by
    intro u hu
    rw [hD, Multiset.mem_filter] at hu
    exact hu.2
  have hF := power_sum_tendsto_zero O hOn
  obtain ⟨u0, hu0w, hu0⟩ := hex
  have hu0D : u0 ∈ D := by rw [hD, Multiset.mem_filter]; exact ⟨hu0w, hu0⟩
  have hj : 1 ≤ Multiset.card D := Multiset.card_pos_iff_exists_mem.mpr ⟨u0, hu0D⟩
  by_cases hcase : 2 ≤ Multiset.card D ∨ ρ < 1
  ·
    have e1 : ∀ᶠ m in atTop, ‖(O.map fun u => u ^ m).sum‖ < 1 / 4 := by
      have := (hF.norm).eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 / 4 by norm_num))
      exact this
    have e2 : ∀ᶠ m in atTop, r ^ m < 1 / 4 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).eventually (gt_mem_nhds (by norm_num))
    have e3 : ∀ᶠ m in atTop, ρ < 1 → ρ ^ m < 1 / 4 := by
      by_cases hρl : ρ < 1
      · exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρl).eventually
          (gt_mem_nhds (by norm_num))).mono (fun m hm _ => hm)
      · exact Eventually.of_forall (fun m h => absurd h hρl)
    obtain ⟨M, hM⟩ := ((e1.and e2).and e3).exists_forall_of_atTop
    obtain ⟨d, hdM, hd⟩ := exists_pow_near_one_simultaneous D hDn (1 / 4) (by norm_num) (max M 1)
    have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hdM
    obtain ⟨⟨hO1, hr1⟩, hρ2⟩ := hM d (le_trans (le_max_left _ _) hdM)
    have hDre : (Multiset.card (D.map fun u => u ^ d) : ℝ) * (3 / 4) ≤
        (D.map fun u => u ^ d).sum.re := by
      apply card_mul_three_quarters_le_sum_re
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
      exact hd u hu
    rw [Multiset.card_map] at hDre
    have hOre : -(1 / 4 : ℝ) < (O.map fun u => u ^ d).sum.re := by
      have := Complex.abs_re_le_norm ((O.map fun u => u ^ d).sum)
      have := (abs_le.mp this).1
      linarith
    have hmain := hRe d hd1
    rw [hsplit d, Complex.add_re] at hmain
    have hρd : ρ ^ d ≤ 1 := pow_le_one₀ hρ0 hρ
    rcases hcase with h2 | hlt
    · have : (2 : ℝ) ≤ (Multiset.card D : ℝ) := by exact_mod_cast h2
      linarith
    · have : (1 : ℝ) ≤ (Multiset.card D : ℝ) := by exact_mod_cast hj
      have := hρ2 hlt
      linarith
  ·
    rw [not_or, not_le, not_lt] at hcase
    obtain ⟨hc1, hρe⟩ := hcase
    have hρeq : ρ = 1 := le_antisymm hρ hρe
    have hcard : Multiset.card D = 1 := by omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
    have hau : a = u0 := by
      rw [ha] at hu0D; exact (Multiset.mem_singleton.mp hu0D).symm
    subst hau
    have hne := hρ1 hρeq a hu0w
    have hi := im_ne_zero_of_norm_one a hu0 hne.1 hne.2
    apply not_tendsto_pow_im_zero a hu0 hi
    have hFi : Tendsto (fun m : ℕ => -((O.map fun u => u ^ m).sum).im) atTop (𝓝 0) := by
      have := (Complex.continuous_im.tendsto 0).comp hF
      simpa using this.neg
    apply hFi.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    have := hIm m hm
    rw [hsplit m, ha, Complex.add_im] at this
    simp at this
    linarith

end UnitDiscPowerSums
end G
end PadicSections
