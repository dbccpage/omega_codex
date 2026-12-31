import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open Matrix
variable {K : Type} [Field K] {R m : ℕ}

theorem ex_wt (B e : Matrix (Fin R) (Fin R) K) (hB : IsUnit B.det) (a : Fin m → Fin R → K) (k : Fin m → ℤ)
    (hspan : ∀ x, ∃ c : Fin m → K, x = ∑ i, c i • a i)
    (horth : ∀ i j v, k i + k j ≠ 1 → B *ᵥ v = a j → a i ⬝ᵥ v = 0) (hsa : B * e = eᵀ * B)
    (hkill : ∀ j v, 1 ≤ k j → B *ᵥ v = a j → e *ᵥ v = 0) : e * e = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin m → Fin R → K, ∀ j, B *ᵥ u j = a j :=
    ⟨fun j => B⁻¹ *ᵥ a j, fun j => by rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]⟩
  have key : ∀ w, e *ᵥ (e *ᵥ w) = 0 := by
    intro w
    have hv : ∀ j, 1 ≤ k j → a j ⬝ᵥ (e *ᵥ w) = 0 := by
      intro j hj
      rw [dotProduct_mulVec, ← mulVec_transpose, ← hu j, mulVec_mulVec, ← hsa, ← mulVec_mulVec,
        hkill j _ hj (hu j), mulVec_zero, zero_dotProduct]
    obtain ⟨c, hc⟩ := hspan (B *ᵥ (e *ᵥ w))
    have h1 : e *ᵥ w = ∑ i, c i • u i := by
      have h2 : B *ᵥ (e *ᵥ w) = B *ᵥ ∑ i, c i • u i := by
        rw [hc, mulVec_sum]; simp only [mulVec_smul, hu]
      have := congrArg (fun x => B⁻¹ *ᵥ x) h2
      simpa only [mulVec_mulVec _ B⁻¹ B, nonsing_inv_mul _ hB, one_mulVec] using this
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 1 ≤ k i)] at h1
    obtain ⟨vp, hvp⟩ : ∃ vp, vp = ∑ i ∈ Finset.univ.filter (fun i => 1 ≤ k i), c i • u i := ⟨_, rfl⟩
    obtain ⟨vm, hvm⟩ : ∃ vm, vm = ∑ i ∈ Finset.univ.filter (fun i => ¬ 1 ≤ k i), c i • u i := ⟨_, rfl⟩
    rw [← hvp, ← hvm] at h1
    have h3 : ∀ j, a j ⬝ᵥ vm = 0 := by
      intro j
      by_cases hj : 1 ≤ k j
      · have h4 : a j ⬝ᵥ vp = 0 := by
          rw [hvp, dotProduct_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          have := (Finset.mem_filter.1 hi).2
          rw [dotProduct_smul, horth j i _ (by omega) (hu i), smul_zero]
        have h5 := hv j hj
        rwa [h1, dotProduct_add, h4, zero_add] at h5
      · rw [hvm, dotProduct_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have := (Finset.mem_filter.1 hi).2
        rw [dotProduct_smul, horth j i _ (by omega) (hu i), smul_zero]
    have h6 : vm = 0 := by
      funext r
      obtain ⟨c', hc'⟩ := hspan (Pi.single r 1)
      have h7 : (Pi.single r 1 : Fin R → K) ⬝ᵥ vm = 0 := by
        rw [hc', sum_dotProduct]
        exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, h3, smul_zero]
      simpa using h7
    rw [h1, h6, add_zero, hvp, mulVec_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mulVec_smul, hkill i _ (Finset.mem_filter.1 hi).2 (hu i), smul_zero]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [mulVec_mulVec] at this
  simpa using this

theorem ex_det_ne (e : Matrix (Fin R) (Fin R) K) (he : e * e = 0) {a : K} (ha : a ≠ 0) :
    (e - a • (1 : Matrix (Fin R) (Fin R) K)).det ≠ 0 := by
  intro h0
  have h1 : (e - a • (1 : Matrix (Fin R) (Fin R) K)) * (e + a • 1) = (-(a * a)) • 1 := by
    simp [sub_mul, mul_add, he, smul_sub, smul_smul]
    abel
  have h2 := congrArg det h1
  rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h2
  exact pow_ne_zero _ (neg_ne_zero.2 (mul_ne_zero ha ha)) h2.symm

theorem ex_count (k : Fin m → ℤ) (s : ℤ → ℕ) (hs : ∀ w, s w = s (1 - w)) (h0 : 1 ≤ s 0)
    (hk : ∀ w : ℤ, (Finset.univ.filter fun i => k i = w).card =
      s w + ((if w = 0 then 1 else 0) + (if w = 1 then 1 else 0))) (hf : {w | s w ≠ 0}.Finite) :
    2 * (∑ᶠ w : ℤ, if w < 0 then s w else 0) + 4 ≤ m := by
  classical
  let T : Finset ℤ := hf.toFinset.filter (· < 0)
  have hT : (∑ᶠ w : ℤ, if w < 0 then s w else 0) = ∑ w ∈ T, s w := by
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      rw [Function.mem_support] at hw
      by_cases h : w < 0
      · rw [if_pos h] at hw
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hf.mem_toFinset.2 hw, h⟩)
      · exact absurd (if_neg h) hw)]
    exact Finset.sum_congr rfl fun w hw => if_pos (Finset.mem_filter.1 hw).2
  have hneg : ∀ w ∈ T, w < 0 := fun w hw => (Finset.mem_filter.1 hw).2
  let T' : Finset ℤ := T.image (fun w => 1 - w)
  have hpos : ∀ w ∈ T', 1 < w := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    have := hneg x hx
    omega
  have hT' : ∑ w ∈ T', s w = ∑ w ∈ T, s w := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    exact Finset.sum_congr rfl fun w _ => (hs w).symm
  have hd : Disjoint T T' := Finset.disjoint_left.2 fun w h1 h2 => by
    have := hneg w h1
    have := hpos w h2
    omega
  have h0' : (0 : ℤ) ∉ insert 1 (T ∪ T') := by
    simp only [Finset.mem_insert, Finset.mem_union]
    rintro (h | h | h)
    · omega
    · have := hneg _ h
      omega
    · have := hpos _ h
      omega
  have h1' : (1 : ℤ) ∉ T ∪ T' := by
    simp only [Finset.mem_union]
    rintro (h | h)
    · have := hneg _ h
      omega
    · have := hpos _ h
      omega
  have hle : ∑ w ∈ insert 0 (insert 1 (T ∪ T')), (Finset.univ.filter fun i => k i = w).card ≤ m := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact (Finset.card_le_univ _).trans (by simp)
  rw [Finset.sum_insert h0', Finset.sum_insert h1', Finset.sum_union hd, hk 0, hk 1] at hle
  have e1 : ∑ w ∈ T, s w ≤ ∑ w ∈ T, (Finset.univ.filter fun i => k i = w).card :=
    Finset.sum_le_sum fun w _ => by rw [hk]; omega
  have e2 : ∑ w ∈ T', s w ≤ ∑ w ∈ T', (Finset.univ.filter fun i => k i = w).card :=
    Finset.sum_le_sum fun w _ => by rw [hk]; omega
  have e3 : s 0 = s 1 := by simpa using hs 0
  simp only [if_true, one_ne_zero, zero_ne_one, if_false] at hle
  rw [hT]
  omega

end AbsoluteGrothendieck.WeightTowerSplitting.Ext
