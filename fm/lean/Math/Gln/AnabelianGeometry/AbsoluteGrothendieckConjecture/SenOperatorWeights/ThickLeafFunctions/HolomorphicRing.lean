import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.GaussNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

theorem gaussLe_mul [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {f g : PS m CC}
    {K L : ℝ} (hf : HasGaussNormLe r f K) (hg : HasGaussNormLe r g L) : HasGaussNormLe r (f * g) (K * L) := by
  classical
  have hK := Le_nonneg hr hf
  have hL := Le_nonneg hr hg
  refine ⟨MvPowerSeries.isRestricted.mul r hf.1 hg.1, fun I => ?_⟩
  rw [MvPowerSeries.coeff_mul]
  rcases (prod_pow_multiIndex_nonneg hr I).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hK hL
  rw [← le_div_iff₀ hpos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hK hL) hpos.le) fun q hq => ?_
  rw [le_div_iff₀ hpos, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, prod_pow_multiIndex_add, norm_mul]
  calc ‖MvPowerSeries.coeff q.1 f‖ * ‖MvPowerSeries.coeff q.2 g‖ * ((∏ i, r i ^ q.1 i) * ∏ i, r i ^ q.2 i)
      = (‖MvPowerSeries.coeff q.1 f‖ * ∏ i, r i ^ q.1 i) *
        (‖MvPowerSeries.coeff q.2 g‖ * ∏ i, r i ^ q.2 i) := by ring
    _ ≤ K * L := mul_le_mul (hf.2 _) (hg.2 _) (mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr _)) hK

theorem expSeries_zero_eq_one : ex (0 : Fin (m + 1) → CC) = (1 : PS m CC) := by
  classical
  ext I
  rw [MvPowerSeries.coeff_one]
  show ∏ i, (0 : CC) ^ I i / ((I i).factorial : CC) = _
  split_ifs with hI
  · subst hI; simp
  · obtain ⟨j, hj⟩ : ∃ j, I j ≠ 0 := by
      by_contra hc; simp only [not_exists, not_not] at hc; exact hI (Finsupp.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])

theorem additiveForm_apply_zero {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (i : Fin (m + 1)) : β i 0 = 0 := by
  have := hβ i 0 0; simpa using this

theorem beta_add_of_lin (io : ℂ_[p] →+* CC) {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    (hl : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) :
    ∀ i a b, β i (a + b) = β i a + β i b := by
  intro i a b
  rw [hl i (a + b), hl i a, hl i b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp [Pi.add_apply, map_add, add_mul]

variable {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem HLe_mono {f : PS m CC} {K K' : ℝ} (hf : HLe β r f K) (hK : K ≤ K') : HLe β r f K' := by
  obtain ⟨T, g, e, hg⟩ := hf
  exact ⟨T, g, e, fun a ha => gaussLe_mono (hg a ha) hK⟩

theorem HLe_mono_r {r' : Fin (m + 1) → ℝ} (hr' : ∀ i, 0 ≤ r' i) (hrr : ∀ i, r' i ≤ r i)
    {f : PS m CC} {K : ℝ} (hf : HLe β r f K) : HLe β r' f K := by
  obtain ⟨T, g, e, hg⟩ := hf
  exact ⟨T, g, e, fun a ha => Le_mono_r hr' hrr (hg a ha)⟩

theorem HLe_zero {K : ℝ} : HLe β r (0 : PS m CC) K := ⟨∅, fun _ => 0, by simp, by simp⟩

theorem HLe_ex (a : Fin (m + 1) → Fin h → ℤ_[p]) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    HLe β r (ex (fun i => β i (a i)) * g) K := ⟨{a}, fun _ => g, by simp, by simpa using hg⟩

theorem HLe_of_Le (hβ0 : ∀ i, β i 0 = 0) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HLe β r g K := by
  have := HLe_ex (β := β) (r := r) 0 hg
  have e : (fun i => β i ((0 : Fin (m + 1) → Fin h → ℤ_[p]) i)) = 0 := funext fun i => hβ0 i
  rwa [e, expSeries_zero_eq_one, one_mul] at this

theorem HLe_neg {f : PS m CC} {K : ℝ} (hf : HLe β r f K) : HLe β r (-f) K := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  refine ⟨T, fun a => -g a, ?_, fun a ha => gaussLe_neg (hg a ha)⟩
  rw [← Finset.sum_neg_distrib]; simp [mul_neg]

theorem HLe_add [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {f g : PS m CC} {K L : ℝ}
    (hf : HLe β r f K) (hg : HLe β r g L) : HLe β r (f + g) (max K L) := by
  classical
  obtain ⟨T, u, rfl, hu⟩ := hf
  obtain ⟨T', v, rfl, hv⟩ := hg
  refine ⟨T ∪ T', fun a => (if a ∈ T then u a else 0) + (if a ∈ T' then v a else 0), ?_, fun a ha => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]
  · have h0 : 0 ≤ max K L := by
      rcases Finset.mem_union.mp ha with h | h
      · exact le_max_of_le_left (Le_nonneg hr (hu a h))
      · exact le_max_of_le_right (Le_nonneg hr (hv a h))
    have e1 : HasGaussNormLe r (if a ∈ T then u a else 0) (max K L) := by
      split_ifs with h
      · exact gaussLe_mono (hu a h) (le_max_left _ _)
      · exact gaussLe_zero r h0
    have e2 : HasGaussNormLe r (if a ∈ T' then v a else 0) (max K L) := by
      split_ifs with h
      · exact gaussLe_mono (hv a h) (le_max_right _ _)
      · exact gaussLe_zero r h0
    have := gaussLe_add hr e1 e2
    rwa [max_self] at this

theorem HLe_sub [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {f g : PS m CC} {K L : ℝ}
    (hf : HLe β r f K) (hg : HLe β r g L) : HLe β r (f - g) (max K L) := by
  rw [sub_eq_add_neg]; exact HLe_add hr hf (HLe_neg hg)
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
