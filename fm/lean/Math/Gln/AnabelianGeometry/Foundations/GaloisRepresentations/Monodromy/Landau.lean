import Gln.AnabelianGeometry.Foundations.Algebra.PowerSums.Recurrence
open Classical
namespace PadicSections.G.FunctionFieldLanglands
theorem LocalSystemEquidistribution.lan_holds : LocalSystemEquidistribution.Lan := by
  intro B h b hb
  by_contra b0
  obtain ⟨n, hn, -, H⟩ := rec_holds ((B.toFinset.filter (· ≠ 0)).image fun x => x / (‖x‖ : ℂ)) (1 / 2) 1 1 (by norm_num) le_rfl (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simp [(Finset.mem_filter.1 hy).2])
  have pos : ∀ x ∈ B, x ≠ 0 → 0 < (x ^ n).re := by
    intro x hx x0
    have h1 := H _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hx, x0⟩))
    have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1)
    rw [Complex.sub_re, Complex.one_re, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re] at h2
    have h3 : 0 < ‖x‖ ^ n := pow_pos (norm_pos_iff.2 x0) n
    exact (div_pos_iff_of_pos_right h3).1 (by linarith [h2.1])
  have h1 := h n hn
  rw [← Complex.coe_reAddGroupHom, map_multiset_sum, Multiset.map_map] at h1
  refine absurd ((Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem _ hb)).trans h1) (not_le.2 (pos b hb b0))
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  by_cases x0 : x = 0
  · simp [x0, zero_pow (show n ≠ 0 by omega)]
  · exact (pos x hx x0).le
end PadicSections.G.FunctionFieldLanglands
