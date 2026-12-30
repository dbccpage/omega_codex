import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.SimpleExtensionClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.EqualNormRoots

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open Polynomial

variable {E : Type} [NormedField E]

theorem exists_separation_radius (x0 : E) : ∀ R : Finset E, x0 ∉ R → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ R, ρ ≤ ‖x0 - r‖ := by
  classical
  intro R
  refine Finset.induction_on R ?_ ?_
  · intro _; exact ⟨1, one_pos, fun r hr => by simp at hr⟩
  · intro a R _ ih h
    have hxa : x0 ≠ a := fun e => h (e ▸ Finset.mem_insert_self a R)
    obtain ⟨ρ, hρ, hρR⟩ := ih (fun hx => h (Finset.mem_insert_of_mem hx))
    refine ⟨min ρ ‖x0 - a‖, lt_min hρ (norm_pos_iff.2 (sub_ne_zero.2 hxa)), fun r hr => ?_⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hρR r hr)

theorem pow_card_le_norm_prod_sub₂ (m : Multiset E) (x0 : E) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ m, t ≤ ‖x0 - a‖) : t ^ Multiset.card m ≤ ‖(m.map fun a => x0 - a).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a m))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (pow_nonneg ht _) (norm_nonneg _)

theorem exists_root_norm_sub_lt_of_norm_eval_lt [IsAlgClosed E] (G : E[X]) (hG : G.Monic) (x0 : E) {t : ℝ} (ht : 0 < t)
    (h : ‖G.eval x0‖ < t ^ G.natDegree) : ∃ r, G.eval r = 0 ∧ ‖x0 - r‖ < t := by
  by_contra hc
  push Not at hc
  have hcard : Multiset.card G.roots = G.natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits G)
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG hcard
  have hev : G.eval x0 = (G.roots.map fun a => x0 - a).prod := by
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have h2 := pow_card_le_norm_prod_sub₂ G.roots x0 ht.le (fun a ha => hc a ((mem_roots hG.ne_zero).1 ha))
  rw [← hev, hcard] at h2
  linarith

theorem ultrametric_norm_finset_sum_le [IsUltrametricDist E] (s : Finset ℕ) (f : ℕ → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  rw [Finset.sum_eq_multiset_sum]
  refine AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.ultrametric_norm_multiset_sum_le _ hC ?_
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
  exact h i hi

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
