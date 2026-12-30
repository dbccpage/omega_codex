import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace WeylCriterionOneBlock
open CyclicBaseChange
variable {n : ℕ} {ι : Type} {T : ℕ → Finset ι}

lemma card_ne (hT : Tendsto (fun X => (T X).card) atTop atTop) :
    ∀ᶠ X in atTop, ((T X).card : ℂ) ≠ 0 := by
  filter_upwards [hT.eventually_ge_atTop 1] with X hX
  exact_mod_cast (by omega : (T X).card ≠ 0)

lemma part1 (hS : WeylOrthonormality) (hW : ∀ Φ : (Fin n → Circle) → ℂ, IsClass Φ → ∀ ε > (0 : ℝ),
      ∃ (s : Finset (Dominant n)) (c : Dominant n → ℂ), (∀ l ∈ s, ∑ i, l.1 i = 0) ∧
        ∀ x, ‖Φ x - ∑ l ∈ s, c l * (eig l fun i => (x i : ℂ)).sum‖ ≤ ε)
    {x : ι → Fin n → Circle} (hT : Tendsto (fun X => (T X).card) atTop atTop)
    (h : ∀ l : Dominant n, ∑ i, l.1 i = 0 → l.1 ≠ 0 → Mean T (fun v => (eig l fun i => (x v i : ℂ)).sum) 0) :
    IsWeylEquidistributed T x := by
  intro Φ hΦ
  refine mean_approx (weyl_one hS) hΦ.1 fun ε hε => ?_
  obtain ⟨s, c, hs, hb⟩ := hW Φ hΦ ε hε
  have hc : ∀ l ∈ s, G T x (chi l) := by
    intro l hl
    refine ⟨continuous_chi l, ?_⟩
    rw [weyl_chi hS]
    by_cases h0 : l = l0 n
    · rw [if_pos h0]
      subst h0
      unfold Mean
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [card_ne hT] with X hX
      simp only [chi, eig_l0, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [div_self hX]
    · rw [if_neg h0]
      exact h l (hs l hl) fun e => h0 (Subtype.ext e)
  have hG := G_sum s c chi hc
  exact ⟨_, hG.1, hb, hG.2⟩

lemma part2 {x : ι → Fin n → Circle} (hE : IsWeylEquidistributed T x) {M : ℕ} (hM : 0 < M) (P : ι → Prop)
    (hP : ∀ v, P v → ∃ i j, i ≠ j ∧ (x v i / x v j) ^ M = 1) : DensityZeroAlong T P := by
  unfold DensityZeroAlong
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_weylIntegral_testFunction_zero (n := n) hM).eventually (Metric.ball_mem_nhds 0 (half_pos hε))).exists
  rw [dist_zero_right] at hk
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hE _ (isClass_testFunction M k)) (ε / 2) (half_pos hε)
  refine ⟨N, fun X hX => ?_⟩
  have a := hN X hX
  rw [dist_eq_norm] at a
  beta_reduce at a
  have b := norm_sub_norm_le ((∑ v ∈ T X, TorusCutoffFunction M k (x v)) / ((T X).card : ℂ)) (weylIntegral (TorusCutoffFunction (n := n) M k))
  have c : (((T X).filter P).card : ℝ) / (T X).card ≤
      ‖(∑ v ∈ T X, TorusCutoffFunction M k (x v)) / ((T X).card : ℂ)‖ := by
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have s1 : ∑ v ∈ T X, TorusCutoffFunction M k (x v) = ((∑ v ∈ T X, max 0 (1 - k * pr M (x v)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      rfl
    rw [s1, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · rw [rootOfUnityRatioProd_eq_zero_iff.2 (hP v hv)]
      simp
    · exact le_max_left _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

lemma part3 {x y : ι → Fin n → Circle} (hT : Tendsto (fun X => (T X).card) atTop atTop)
    (hE : IsWeylEquidistributed T x) {P : ι → Prop} (hP : DensityZeroAlong T P)
    (hc : ∀ᶠ v in cofinite, P v ∨ ∃ s : Perm (Fin n), y v = x v ∘ s) : IsWeylEquidistributed T y := by
  intro Φ hΦ
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, ‖Φ z‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.1.continuousOn
    exact ⟨B, fun z => hB z (Set.mem_univ z)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB fun _ => 1)
  have hF := Filter.eventually_cofinite.1 hc
  have key : ∀ v, ‖Φ (y v) - Φ (x v)‖ ≤ 2 * B * (if P v ∨ v ∈ hF.toFinset then 1 else 0) := by
    intro v
    by_cases h : P v ∨ v ∈ hF.toFinset
    · rw [if_pos h, mul_one]
      calc _ ≤ ‖Φ (y v)‖ + ‖Φ (x v)‖ := norm_sub_le _ _
        _ ≤ 2 * B := by linarith [hB (y v), hB (x v)]
    · rw [if_neg h, mul_zero, norm_le_zero_iff, sub_eq_zero]
      obtain ⟨h1, h2⟩ := not_or.1 h
      have h3 : P v ∨ ∃ s : Perm (Fin n), y v = x v ∘ s := by
        by_contra hh
        exact h2 (hF.mem_toFinset.2 hh)
      obtain ⟨s, hs⟩ := h3.resolve_left h1
      rw [hs, hΦ.2.1]
  have hd : Tendsto (fun X => (∑ v ∈ T X, Φ (y v)) / ((T X).card : ℂ) -
      (∑ v ∈ T X, Φ (x v)) / ((T X).card : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun X => norm_nonneg _) (g := fun X => 2 * B *
      ((((T X).filter P).card : ℝ) / (T X).card + (hF.toFinset.card : ℝ) / (T X).card))
      (fun X => ?_) ?_
    · rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, ← add_div,
        ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hsub : ((T X).filter fun v => P v ∨ v ∈ hF.toFinset) ⊆ (T X).filter P ∪ hF.toFinset := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
        tauto
      have hcard : (((T X).filter fun v => P v ∨ v ∈ hF.toFinset).card : ℝ) ≤
          ((T X).filter P).card + hF.toFinset.card := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc _ ≤ ∑ v ∈ T X, ‖Φ (y v) - Φ (x v)‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ T X, 2 * B * (if P v ∨ v ∈ hF.toFinset then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun v _ => key v
        _ = 2 * B * (((T X).filter fun v => P v ∨ v ∈ hF.toFinset).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by linarith)
    · have h2 : Tendsto (fun X => (hF.toFinset.card : ℝ) / (T X).card) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hT)
      simpa using (hP.add h2).const_mul (2 * B)
  have h4 := (hE Φ hΦ).add hd
  rw [add_zero] at h4
  exact h4.congr fun X => by ring

end WeylCriterionOneBlock
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem wE : WeylCriterion := by
  intro hgt hS hWD n ι T x hT
  exact ⟨fun h => WeylCriterionOneBlock.part1 hS (hWD hgt n) hT h, fun hE _ hM => WeylCriterionOneBlock.part2 hE hM _ fun _ h => h,
    fun hE _ _ hP hc => WeylCriterionOneBlock.part3 hT hE hP hc⟩

end SchurFunctorLifts
end
end
