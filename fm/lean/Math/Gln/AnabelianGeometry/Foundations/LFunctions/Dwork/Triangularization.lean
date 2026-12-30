import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ContractionFixedPoint
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.MatrixUnits
noncomputable section
open Classical Matrix Finset
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
theorem exists_left_inverse_slope_block_diagonal {R : Type} [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (Ψ : ℕ → ℕ → R) (sl : ℕ → ℕ) (D : ℕ)
    (h1 : ∀ u w, sl u ≠ sl w → π ∣ Ψ u w) (hU : IsUnit (cut Ψ D)) : ∃ V : ℕ → ℕ → R, (∀ k j, sl k ≠ sl j → V k j = 0) ∧ (∀ k j, D ≤ j → V k j = 0) ∧
    ∀ k w, k < D → w < D → ∑ j ∈ range D, V k j * (if sl j = sl w then Ψ j w else 0) = if k = w then 1 else 0 := by
  have hΔ : IsUnit (cut (fun j w => if sl j = sl w then Ψ j w else 0) D) := by
    refine isUnit_matrix_of_congr_of_isAdicComplete π hU fun i j => ?_
    simp only [cut, Matrix.of_apply]
    split_ifs with h
    · simp
    · simpa using h1 _ _ h
  obtain ⟨W, -, hW⟩ := isUnit_iff_exists.1 hΔ
  refine ⟨fun k j => if h : k < D ∧ j < D ∧ sl k = sl j then W ⟨k, h.1⟩ ⟨j, h.2.1⟩ else 0, fun k j h => dif_neg (by tauto),
    fun k j h => dif_neg (by omega), fun k w hk hw => ?_⟩
  by_cases hs : sl k = sl w
  · have := congrFun (congrFun hW ⟨k, hk⟩) ⟨w, hw⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Fin.mk.injEq] at this
    rw [← this, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cut, Matrix.of_apply]
    by_cases h : sl j = sl w
    · rw [dif_pos ⟨hk, j.2, hs.trans h.symm⟩]
    · simp [h]
  · rw [if_neg (fun h => hs (by rw [h]))]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : sl j = sl w
    · exact mul_eq_zero_of_left (dif_neg (by omega)) _
    · simp [h]
theorem triangularization_congruence {R : Type} [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (si : R ≃+* R) (Ψ : ℕ → ℕ → R) (sl : ℕ → ℕ) (D B : ℕ)
    (hπ : si π = π) (hD : Dec π Ψ) (hs : ∀ u, (D ≤ u → sl u = B) ∧ (u < D → sl u < B))
    (h1 : ∀ u w, sl u ≠ sl w → π ∣ Ψ u w) (hU : IsUnit (cut Ψ D)) : ∃ X T : ℕ → ℕ → R, (∀ u w, π ∣ X u w) ∧ (∀ u w, sl w < sl u → T u w = 0) ∧
    (∀ u w, sl u = sl w → π ∣ T u w - Ψ u w) ∧ ∀ c, ∃ H, ∀ h, H ≤ h → ∀ u w,
      π ^ c ∣ π ^ sl u * Ψ u w + ∑ k ∈ range h, π ^ sl u * Ψ u k * si (X k w) - (π ^ sl u * T u w + ∑ k ∈ range h, X u k * (π ^ sl k * T k w)) := by
  obtain ⟨V, hV1, hV2, hV⟩ := exists_left_inverse_slope_block_diagonal π Ψ sl D h1 hU
  have h2 : ∀ u w, ∃ y, Ψ u w = (if sl u = sl w then Ψ u w else 0) + π * y := by
    intro u w
    split_ifs with h
    · exact ⟨0, by simp⟩
    · obtain ⟨y, hy⟩ := h1 u w h; exact ⟨y, by rw [zero_add]; exact hy⟩
  choose Ψ1 hΨ using h2
  let lo : (ℕ × ℕ → R) → ℕ → ℕ → R := fun M u k => if sl k < sl u then M (u, k) else 0
  let up : (ℕ × ℕ → R) → ℕ → ℕ → R := fun M u k => if sl k < sl u then 0 else M (u, k)
  let Y : (ℕ × ℕ → R) → ℕ → ℕ → R := fun M u j => ∑ k ∈ range D, lo M u k * V k j
  let Z : (ℕ × ℕ → R) → ℕ → ℕ → R := fun M u j => π ^ (sl u - sl j - 1) * Y M u j
  obtain ⟨M, hM⟩ := exists_approx_fixedPoint_of_cauchy_contractions (α := ℕ × ℕ) π (fun h M a => Ψ1 a.1 a.2 + π *
    (∑ k ∈ range h, Ψ a.1 k * si (Z M k a.2) - ∑ k ∈ range D, Y M a.1 k * up M k a.2)) (by
      intro h c x y hxy a
      have a1 : ∀ u k, π ^ c ∣ lo x u k - lo y u k := fun u k => by
        simp only [lo]; split_ifs
        · exact hxy _
        · simp
      have a2 : ∀ u k, π ^ c ∣ up x u k - up y u k := fun u k => by
        simp only [up]; split_ifs
        · simp
        · exact hxy _
      have a3 : ∀ u k, π ^ c ∣ Y x u k - Y y u k := fun u k => by
        simp only [Y]
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun j _ => by rw [← sub_mul]; exact (a1 _ _).mul_right _
      have a4 : ∀ u k, π ^ c ∣ si (Z x u k) - si (Z y u k) := fun u k => by
        rw [← map_sub]
        refine pow_dvd_map_of_fixed hπ ?_
        simp only [Z]
        rw [← mul_sub]; exact (a3 _ _).mul_left _
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ', sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine mul_dvd_mul_left π (dvd_sub (Finset.dvd_sum fun j _ => ?_) (Finset.dvd_sum fun j _ => ?_))
      · rw [← mul_sub]; exact (a4 _ _).mul_left _
      · have := dvd_add ((a3 a.1 j).mul_right (up x j a.2)) ((a2 j a.2).mul_left (Y y a.1 j))
        convert this using 1; ring) (by
      intro c
      obtain ⟨H, hH⟩ := hD c
      refine ⟨H, fun h hh x a => ?_⟩
      rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, ← Finset.sum_Ico_eq_sub _ hh]
      exact (Finset.dvd_sum fun j hj => (hH j (Finset.mem_Ico.1 hj).1 a.1).2.mul_right _).mul_left _)
  have hY0 : ∀ u j, ¬ sl j < sl u → Y M u j = 0 := fun u j h => Finset.sum_eq_zero fun k _ => by
    by_cases e : sl k = sl j
    · simp only [lo]; rw [if_neg (by omega), zero_mul]
    · rw [hV1 _ _ e, mul_zero]
  have hY1 : ∀ u j, D ≤ j → Y M u j = 0 := fun u j h => Finset.sum_eq_zero fun k _ => by rw [hV2 _ _ h, mul_zero]
  have hB : ∀ u, sl u ≤ B := fun u => by have := hs u; omega
  have hYΔ : ∀ u w, ∑ j ∈ range D, Y M u j * (if sl j = sl w then Ψ j w else 0) = lo M u w := by
    intro u w
    by_cases hw : w < D
    · simp only [Y, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ k ∈ range D, ∑ j ∈ range D, lo M u k * V k j * (if sl j = sl w then Ψ j w else 0) = if k = w then lo M u k else 0 := by
        intro k hk
        simp only [mul_assoc]
        rw [← Finset.mul_sum, hV k w (Finset.mem_range.1 hk) hw]; simp
      rw [Finset.sum_congr rfl this]
      simp [hw]
    · have e := (hs w).1 (by omega)
      have := hB u
      simp only [lo]
      rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := (hs j).2 (Finset.mem_range.1 hj)
      rw [if_neg (by omega), mul_zero]
  have hZ : ∀ u k, π * Z M u k * π ^ sl k = π ^ sl u * Y M u k := by
    intro u k
    by_cases h : sl k < sl u
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
      simp only [Z]
      rw [hm, show sl k + m + 1 - sl k - 1 = m by omega]; ring
    · simp only [Z]; rw [hY0 u k h]; simp
  refine ⟨fun u w => π * (π * Z M u w), fun u w => (if sl u = sl w then Ψ u w else 0) + π * up M u w, fun u w => Dvd.intro _ rfl,
    fun u w h => ?_, fun u w h => ?_, fun c => ?_⟩
  · simp only [up]; rw [if_neg (by omega), if_pos h]; simp
  · simp [h]
  obtain ⟨H, hH⟩ := hM c
  refine ⟨max H D, fun h hh u w => ?_⟩
  have h3 := hH h ((le_max_left _ _).trans hh) (u, w)
  have e1 : M (u, w) = lo M u w + up M u w := by simp only [lo, up]; split_ifs <;> simp
  have e2 : ∑ k ∈ range h, π ^ sl u * Ψ u k * si (π * (π * Z M k w)) = π ^ sl u * π * π * ∑ k ∈ range h, Ψ u k * si (Z M k w) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_mul, hπ]; ring
  have e3 : ∑ k ∈ range h, π * (π * Z M u k) * (π ^ sl k * ((if sl k = sl w then Ψ k w else 0) + π * up M k w)) =
      π ^ sl u * π * (lo M u w + π * ∑ k ∈ range D, Y M u k * up M k w) := by
    rw [← hYΔ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono ((le_max_right _ _).trans hh)) (fun k hk => ?_) (fun k _ => ?_)
    · have : D ≤ k := by simpa using (Finset.mem_sdiff.1 hk).2
      simp only [Z]; rw [hY1 u k this]; simp
    · linear_combination (-π * ((if sl k = sl w then Ψ k w else 0) + π * up M k w)) * hZ u k
  have := h3.mul_left (-(π ^ sl u * π))
  convert this using 1
  simp only []
  rw [e2, e3, e1]
  linear_combination (π ^ sl u) * hΨ u w
end PadicSections.G.FunctionFieldLanglands.DworkTheory
