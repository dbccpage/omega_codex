import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.GaussElement

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem gh_sub_le (a b : CC) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem isGaussElementOver_topologicalClosure {K : Subfield CC} {s : CC} (h : isGaussElementOver K s) : isGaussElementOver K.topologicalClosure s := by
  classical
  intro Q hQ
  have hs : ‖s‖ ≤ 1 := (norm_eq_one_of_isGaussElementOver h).le
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp only [eval_zero, norm_zero]
    exact le_antisymm (polynomialGaussNorm_nonneg _) (polynomialGaussNorm_le_of_coeff_le _ fun i => by simp)
  set r := polynomialGaussNorm Q
  have hr : 0 < r := by
    obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra hc; push_neg at hc; exact hQ0 (Polynomial.ext hc)
    exact (norm_pos_iff.2 hi).trans_le (norm_coeff_le_polynomialGaussNorm Q i)
  have hex : ∀ i, ∃ c ∈ K, dist (Q.coeff i) c < r := fun i => Metric.mem_closure_iff.1 (hQ i) r hr
  choose c hcK hc using hex
  set N := Q.natDegree + 1
  set Q' : Polynomial CC := ∑ i ∈ Finset.range N, C (c i) * X ^ i
  have hQ'c : ∀ i, Q'.coeff i = if i < N then c i else 0 := fun i => by
    simp only [Q', Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hQ'K : ∀ i, Q'.coeff i ∈ K := fun i => by
    rw [hQ'c]; split_ifs
    · exact hcK i
    · exact zero_mem K
  have hD : ∀ i, ‖(Q - Q').coeff i‖ < r := fun i => by
    rw [Polynomial.coeff_sub, hQ'c]; split_ifs with hi
    · rw [← dist_eq_norm]; exact hc i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, norm_zero]; exact hr
  have hDg : polynomialGaussNorm (Q - Q') < r := by
    obtain ⟨i, hi⟩ := exists_norm_coeff_eq_polynomial_gaussNorm (Q - Q'); rw [← hi]; exact hD i
  obtain ⟨i0, hi0⟩ := exists_norm_coeff_eq_polynomial_gaussNorm Q
  have hQ'g : polynomialGaussNorm Q' = r := by
    apply le_antisymm
    · refine polynomialGaussNorm_le_of_coeff_le _ fun i => ?_
      have e : Q'.coeff i = Q.coeff i - (Q - Q').coeff i := by rw [Polynomial.coeff_sub]; ring
      rw [e]
      refine (gh_sub_le _ _).trans (max_le (norm_coeff_le_polynomialGaussNorm Q i) (hD i).le)
    · have e1 : ‖Q'.coeff i0 - Q.coeff i0‖ < ‖Q.coeff i0‖ := by
        rw [hi0, norm_sub_rev, ← Polynomial.coeff_sub]; exact hD i0
      exact (hi0.symm.trans (gh_ne e1).symm).trans_le (norm_coeff_le_polynomialGaussNorm Q' i0)
  have h1 : ‖Q'.eval s‖ = r := by rw [h Q' hQ'K, hQ'g]
  have h2 : ‖Q.eval s - Q'.eval s‖ < ‖Q'.eval s‖ := by
    rw [h1, ← Polynomial.eval_sub]; exact (norm_eval_le_polynomialGaussNorm _ hs).trans_lt hDg
  rw [gh_ne h2, h1]

variable [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {p : ℕ} [Fact p.Prime]

theorem gh_dist_alg (K : Subfield CC) (hK : IsClosed (K : Set CC)) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    {s : CC} (h : isGaussElementOver K s) (c : CC) (hc : IsAlgebraic K c) (hc1 : ‖c‖ ≤ 1) : ‖s - c‖ = 1 := by
  have hs1 := norm_eq_one_of_isGaussElementOver h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnt : ∃ x ∈ K, 1 < ‖x‖ := ⟨(p : CC)⁻¹, inv_mem (natCast_mem K p), by
    rw [norm_inv, hp, inv_inv]; exact hp1⟩
  have hint : IsIntegral K c := hc.isIntegral
  set f := (minpoly K c).map (algebraMap K CC)
  have hfm : f.Monic := (minpoly.monic hint).map _
  have hfK : ∀ i, f.coeff i ∈ K := fun i => by rw [Polynomial.coeff_map]; exact ((minpoly K c).coeff i).2
  have h1 : 1 ≤ ‖f.eval s‖ := by
    rw [h f hfK]
    have := norm_coeff_le_polynomialGaussNorm f f.natDegree
    rwa [hfm.coeff_natDegree, norm_one] at this
  have hsplit := (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hfm s
  rw [hsplit, norm_multiset_prod_eq_prod_norm, Multiset.map_map] at h1
  have hroot : ∀ r ∈ f.roots, ‖r‖ = ‖c‖ := fun r hr => by
    have hr' : Polynomial.aeval r (minpoly K c) = 0 := by
      have := (Polynomial.mem_roots hfm.ne_zero).1 hr
      rw [Polynomial.IsRoot, Polynomial.eval_map] at this
      rw [Polynomial.aeval_def]; exact this
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases.norm_eq_of_aeval_minpoly_eq_zero K hK hnt c r hc hr'
  have hle : ∀ r ∈ f.roots, 0 ≤ ((‖·‖) ∘ (s - ·)) r ∧ ((‖·‖) ∘ (s - ·)) r ≤ 1 := fun r hr =>
    ⟨norm_nonneg _, (gh_sub_le s r).trans
      (max_le hs1.le ((hroot r hr).trans_le hc1))⟩
  have hcr : c ∈ f.roots := by
    rw [Polynomial.mem_roots hfm.ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
      minpoly.aeval]
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hcr
  have hm' := multiset_map_prod_nonneg_and_le_one m ((‖·‖) ∘ (s - ·)) fun x hx => hle x (hm ▸ Multiset.mem_cons_of_mem hx)
  rw [hm, Multiset.map_cons, Multiset.prod_cons] at h1
  apply le_antisymm (hle c hcr).2
  by_contra hlt
  push_neg at hlt
  have : ((‖·‖) ∘ (s - ·)) c * (m.map ((‖·‖) ∘ (s - ·))).prod < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hm'.2).trans_lt hlt
  exact absurd h1 (not_le.2 this)

theorem gh_dist (K : Subfield CC) (hK : IsClosed (K : Set CC)) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    {s : CC} (h : isGaussElementOver K s) (c : CC) (hc : c ∈ gh_Ab K) : ‖s - c‖ = max 1 ‖c‖ := by
  have hs1 := norm_eq_one_of_isGaussElementOver h
  by_cases hc1 : ‖c‖ ≤ 1
  · rw [max_eq_left hc1]
    obtain ⟨c', hc', hd⟩ := Metric.mem_closure_iff.1 hc 1 one_pos
    have hc'1 : ‖c'‖ ≤ 1 := by
      have e : c' = c - (c - c') := by ring
      rw [e]; exact (gh_sub_le _ _).trans (max_le hc1 (by rw [← dist_eq_norm]; exact hd.le))
    have h2 := gh_dist_alg K hK hp h c' (mem_algebraicClosure_iff.1 hc') hc'1
    have h3 : ‖(s - c) - (s - c')‖ < ‖s - c'‖ := by
      rw [h2, show (s - c) - (s - c') = c' - c by ring, norm_sub_rev, ← dist_eq_norm]; exact hd
    rw [gh_ne h3, h2]
  · push_neg at hc1
    rw [max_eq_right hc1.le]
    have h3 : ‖(s - c) - (-c)‖ < ‖-c‖ := by rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hs1]; exact hc1
    rw [gh_ne h3, norm_neg]

theorem isGaussElementOver_closure_algebraicClosure (K : Subfield CC) (hK : IsClosed (K : Set CC)) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    {s : CC} (h : isGaussElementOver K s) : isGaussElementOver (gh_Ab K) s := by
  intro Q hQ
  have hs1 := norm_eq_one_of_isGaussElementOver h
  apply le_antisymm (norm_eval_le_polynomialGaussNorm Q hs1.le)
  by_cases hQ0 : Q = 0
  · subst hQ0; simp only [eval_zero, norm_zero]
    exact polynomialGaussNorm_le_of_coeff_le _ fun i => by simp
  have hsp := IsAlgClosed.splits Q
  have hrAb : ∀ r ∈ Q.roots, r ∈ gh_Ab K := fun r hr =>
    gh_Ab_mem K hp r ⟨Q, hQ0, hQ, ((Polynomial.mem_roots hQ0).1 hr)⟩
  have hev := hsp.eval_eq_prod_roots s
  have e1 : ‖Q.eval s‖ = ‖Q.leadingCoeff‖ * (Q.roots.map fun r => max 1 ‖r‖).prod := by
    rw [hev, norm_mul, norm_multiset_prod_eq_prod_norm, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun r hr => gh_dist K hK hp h r (hrAb r hr)
  rw [e1]
  conv_lhs => rw [hsp.eq_prod_roots]
  refine (polynomialGaussNorm_mul_le _ _).trans (mul_le_mul (polynomialGaussNorm_C_le _) ?_ (polynomialGaussNorm_nonneg _) (norm_nonneg _))
  refine (gn1_mprod _).trans ?_
  rw [Multiset.map_map]
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun r _ => polynomialGaussNorm_nonneg _) fun r _ => polynomialGaussNorm_X_sub_C_le r

end AbsoluteGrothendieck.W71.GaussFamilies
