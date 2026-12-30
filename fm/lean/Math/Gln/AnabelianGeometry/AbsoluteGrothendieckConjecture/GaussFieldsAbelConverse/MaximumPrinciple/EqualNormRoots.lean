import Mathlib

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open Polynomial

theorem ultrametric_norm_multiset_sum_le {E : Type*} [NormedField E] [IsUltrametricDist E] (m : Multiset E) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ a ∈ m, ‖a‖ ≤ C) : ‖m.sum‖ ≤ C := by
  induction m using Multiset.induction_on with
  | empty => simpa using hC
  | cons a m ih =>
    rw [Multiset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max a m.sum).trans
      (max_le (h a (Multiset.mem_cons_self a m)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem norm_multiset_prod_eq_pow_card {E : Type*} [NormedField E] (m : Multiset E) {r : ℝ} (h : ∀ a ∈ m, ‖a‖ = r) :
    ‖m.prod‖ = r ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a m),
      ih fun b hb => h b (Multiset.mem_cons_of_mem hb), Multiset.card_cons, pow_succ']

theorem norm_esymm_le_pow₂ {E : Type*} [NormedField E] [IsUltrametricDist E] (s : Multiset E) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ a ∈ s, ‖a‖ = r) (k : ℕ) : ‖s.esymm k‖ ≤ r ^ k := by
  unfold Multiset.esymm
  refine ultrametric_norm_multiset_sum_le _ (pow_nonneg hr k) ?_
  intro a ha
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨hts, htk⟩ := Multiset.mem_powersetCard.1 ht
  rw [norm_multiset_prod_eq_pow_card t (fun b hb => h b (Multiset.mem_of_le hts hb)), htk]

theorem norm_coeff_le_of_roots_norm_eq {E : Type*} [NormedField E] [IsUltrametricDist E] (χ : Polynomial E)
    (hm : χ.Monic) (hs : χ.Splits) {r : ℝ} (hr : 0 ≤ r) (h : ∀ a ∈ χ.roots, ‖a‖ = r) :
    (∀ j, ‖χ.coeff j‖ ≤ r ^ (χ.natDegree - j)) ∧ ‖χ.coeff 0‖ = r ^ χ.natDegree := by
  have hcard := splits_iff_card_roots.1 hs
  refine ⟨fun j => ?_, ?_⟩
  · rcases le_or_gt j χ.natDegree with hj | hj
    · rw [coeff_eq_esymm_roots_of_card hcard hj, hm.leadingCoeff, one_mul, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul]
      exact norm_esymm_le_pow₂ _ hr h _
    · rw [coeff_eq_zero_of_natDegree_lt hj, norm_zero]; exact pow_nonneg hr _
  · rw [hs.coeff_zero_eq_prod_roots_of_monic hm, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_multiset_prod_eq_pow_card _ h, hcard]

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
