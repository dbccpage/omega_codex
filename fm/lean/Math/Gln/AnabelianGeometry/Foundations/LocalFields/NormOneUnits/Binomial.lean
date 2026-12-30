import Mathlib
namespace PadicSections.G.PadicUnitGroups
open Finset in
theorem norm_add_one_pow_sub_one_sub_pow_le₂ {l : ℕ} [hl : Fact l.Prime] (x : ℂ_[l]) (hx : ‖x‖ ≤ 1) :
    ‖(x + 1) ^ l - 1 - x ^ l‖ ≤ (l : ℝ)⁻¹ * ‖x‖ := by
  have hl1 : 1 ≤ l := hl.out.one_lt.le
  have hexp : (x + 1) ^ l - 1 - x ^ l = ∑ m ∈ Ioo 0 l, x ^ m * (l.choose m : ℂ_[l]) := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    have hr : range (l + 1) = insert l (insert 0 (Ioo 0 l)) := by
      ext m; simp only [mem_range, mem_insert, mem_Ioo]; omega
    rw [hr, sum_insert (by simp; omega), sum_insert (by simp)]
    simp
    ring
  rw [hexp]
  have hln : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
    have := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    have e1 : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
    rw [← e1, this, Padic.norm_p]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro m hm
  rw [mem_Ioo] at hm
  obtain ⟨c, hc⟩ := hl.out.dvd_choose_self (by omega) hm.2
  rw [norm_mul, hc, Nat.cast_mul, norm_mul, hln]
  have h1 : ‖x ^ m‖ ≤ ‖x‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hx (by omega)
  have h2 : ‖(c : ℂ_[l])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ c
  calc ‖x ^ m‖ * ((l : ℝ)⁻¹ * ‖(c : ℂ_[l])‖) ≤ ‖x‖ * ((l : ℝ)⁻¹ * 1) := by gcongr
    _ = (l : ℝ)⁻¹ * ‖x‖ := by ring
end PadicSections.G.PadicUnitGroups
