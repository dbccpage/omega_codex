import Mathlib

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open Polynomial

theorem norm_root_le_of_norm_coeff_le {E : Type*} [NormedField E] [IsUltrametricDist E] (f : E[X]) (hf : f.Monic)
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ j, ‖f.coeff j‖ ≤ r ^ (f.natDegree - j)) (u : E)
    (hu : f.eval u = 0) : ‖u‖ ≤ r := by
  by_contra hlt
  push_neg at hlt
  set m := f.natDegree
  have hm0 : m ≠ 0 := by
    intro h0
    rw [hf.natDegree_eq_zero] at h0
    rw [h0, eval_one] at hu; exact one_ne_zero hu
  have hu0 : 0 < ‖u‖ := hr.trans_lt hlt
  rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul] at hu
  have hkey : ‖∑ j ∈ Finset.range m, f.coeff j * u ^ j‖ < ‖u‖ ^ m := by
    obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 hm0) (fun j => f.coeff j * u ^ j)
    refine hle.trans_lt ?_
    have hjm : j < m := Finset.mem_range.1 hj
    rw [norm_mul, norm_pow]
    calc ‖f.coeff j‖ * ‖u‖ ^ j ≤ r ^ (m - j) * ‖u‖ ^ j :=
          mul_le_mul_of_nonneg_right (hc j) (pow_nonneg (norm_nonneg _) _)
      _ < ‖u‖ ^ (m - j) * ‖u‖ ^ j :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hr (by omega)) (pow_pos hu0 _)
      _ = ‖u‖ ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm.le]
  have e : ‖u‖ ^ m = ‖∑ j ∈ Finset.range m, f.coeff j * u ^ j‖ := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right hu, norm_neg]
  linarith

theorem mprod_le {E : Type*} [NormedField E] (t : Multiset E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ t, ‖a‖ ≤ r) : ‖t.prod‖ ≤ r ^ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a t))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) hr

theorem norm_root_eq_of_norm_coeff_zero_eq {E : Type*} [NormedField E] (f : E[X]) (hf : f.Monic) (hs : f.Splits)
    {r : ℝ} (hr : 0 ≤ r) (hle : ∀ a ∈ f.roots, ‖a‖ ≤ r) (h0 : ‖f.coeff 0‖ = r ^ f.natDegree)
    (u : E) (hu : f.eval u = 0) : ‖u‖ = r := by
  have hmem : u ∈ f.roots := (mem_roots hf.ne_zero).2 hu
  refine le_antisymm (hle u hmem) ?_
  rcases hr.eq_or_lt with hr0 | hr0
  · rw [← hr0]; exact norm_nonneg _
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard := splits_iff_card_roots.1 hs
  rw [ht, Multiset.card_cons] at hcard
  have hprod : ‖f.coeff 0‖ = ‖u‖ * ‖t.prod‖ := by
    rw [hs.coeff_zero_eq_prod_roots_of_monic hf, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, ht, Multiset.prod_cons, norm_mul]
  have ht' := mprod_le t hr fun b hb => hle b (by rw [ht]; exact Multiset.mem_cons_of_mem hb)
  rw [h0, ← hcard, pow_succ'] at hprod
  have hpos : 0 < r ^ Multiset.card t := pow_pos hr0 _
  by_contra hlt
  push_neg at hlt
  have : ‖u‖ * ‖t.prod‖ < r * r ^ Multiset.card t :=
    calc ‖u‖ * ‖t.prod‖ ≤ ‖u‖ * r ^ Multiset.card t :=
          mul_le_mul_of_nonneg_left ht' (norm_nonneg _)
      _ < r * r ^ Multiset.card t := mul_lt_mul_of_pos_right hlt hpos
  linarith

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
