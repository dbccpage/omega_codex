import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.DiscParts

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
open scoped Classical
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ} {G : Finset CC}
  {W : Type} [AddCommGroup W] [Module CC W]

theorem lt_norm_sub_of_lt_of_norm_sub_le {a b g : CC} (h : μ < ‖a - b‖) (hg : ‖g - b‖ ≤ μ) : μ < ‖g - a‖ := by
  by_contra hc
  have h1 := IsUltrametricDist.norm_add_le_max (a - g) (g - b)
  rw [sub_add_sub_cancel, norm_sub_rev a g] at h1
  exact absurd (h1.trans (max_le (not_lt.1 hc) hg)) (not_le.2 h)

theorem seminorm_aeval_indicator_sum_le_half (hμ : 0 < μ) {P : CC → ℕ → CC[X]}
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {n : Seminorm CC W} (hu : ∀ x y : W, n (x + y) ≤ max (n x) (n y)) {A : Module.End CC W}
    (hA : ∀ (Q : CC[X]) (B : ℝ) (x : W), 0 ≤ B → PLe G μ Q B → n (aeval A Q x) ≤ B * n x)
    {q' : ℕ} (c : Fin q' → CC) (o : Fin q' → W)
    (ho : ∀ j, ∃ K : ℝ, ∀ k : ℕ, n (aeval A ((X - C (c j)) ^ k) (o j)) ≤ K * μ ^ k)
    {g : CC} (hg : g ∈ G) (hc : ∀ j, μ < ‖g - c j‖) {N : ℕ} (hN : (1 : ℝ) / (N + 1) ≤ 1 / 2) :
    n (aeval A (P g N) (∑ j, o j)) ≤ 1 / 2 * n (∑ j, o j) := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set T : ℝ := ∑ j, n (o j) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => apply_nonneg n _
  set κ : ℝ := min (1 / 2) (e / (T + 1)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hκ2 : κ * (T + 1) ≤ e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨N0, hN0⟩ := eventually_isDiscPartSeminormFamily hμ hP hu hA hκ0 hκ1.le
  obtain ⟨N1, hN1⟩ := exists_forall_one_div_nat_add_one_le (e := 1 / 2) (by positivity)
  have F := hN0 (max N0 N1) (le_max_left _ _)
  have e1 := hN1 (max N0 N1) (le_max_right _ _)
  set N' := max N0 N1
  have h0 := apply_nonneg n (∑ j, o j)
  have e : aeval A (P g N) (∑ j, o j) = aeval A (P g N - P g N') (∑ j, o j) + ∑ j, aeval A (P g N') (o j) := by
    rw [map_sub, LinearMap.sub_apply, ← map_sum, sub_add_cancel]
  rw [e]
  refine (hu _ _).trans (max_le ((hA _ (1 / 2) _ (by norm_num) ?_).trans (by linarith)) ?_)
  · refine (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g' hg' => ?_
    have e : P g N - P g N' = (P g N - if g = g' then 1 else 0) - (P g N' - if g = g' then 1 else 0) := by ring
    rw [e]
    exact (discGaussNorm_sub hμ _ _ _).trans (max_le ((hP g hg g' hg' N).trans hN) ((hP g hg g' hg' N').trans e1))
  · refine seminorm_sum_le_of_ultrametric hu _ _ (by positivity) fun j _ => ?_
    obtain ⟨K, hK⟩ := ho j
    have h1 := discPart_le_of_approximate_orbit F hμ hκ0 hκ1 (c j) (fun k => aeval A ((X - C (c j)) ^ k) (o j)) (fun k => by
      have : aeval A ((X - C (c j)) ^ (k + 1)) (o j) = A (aeval A ((X - C (c j)) ^ k) (o j)) -
          c j • aeval A ((X - C (c j)) ^ k) (o j) := by
        rw [pow_succ', map_mul, Module.End.mul_apply]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [this, sub_self, map_zero]
      exact mul_nonneg (by positivity) (apply_nonneg n _)) K hK hg (hc j)
    simp only [pow_zero, map_one, Module.End.one_apply, Seminorm.comp_apply] at h1
    have h2 : n (o j) ≤ T := Finset.single_le_sum (f := fun j => n (o j)) (fun j _ => apply_nonneg n _)
      (Finset.mem_univ j)
    nlinarith

theorem seminorm_orbit_nonpos_of_separated (hμ : 0 < μ) (hG : AbsoluteGrothendieck.DiscClassDeformation.Far G μ)
    {n : Seminorm CC W} (hu : ∀ x y : W, n (x + y) ≤ max (n x) (n y)) {A : Module.End CC W}
    (hA : ∀ (Q : CC[X]) (B : ℝ) (x : W), 0 ≤ B → PLe G μ Q B → n (aeval A Q x) ≤ B * n x)
    {q q' : ℕ} (y : Fin q → CC) (z : Fin q → ℕ → W) (c : Fin q' → CC) (o : Fin q' → W)
    (hy : ∀ i i', i ≠ i' → μ < ‖y i - y i'‖) (hz : ∀ i, ∃ K : ℝ, ∀ k : ℕ, n (z i k) ≤ K * μ ^ k)
    (hr : ∀ i k, n (z i (k + 1) - (A (z i k) - y i • z i k)) ≤ 1 / 2 * μ * n (z i k))
    (ho : ∀ j, ∃ K : ℝ, ∀ k : ℕ, n (aeval A ((X - C (c j)) ^ k) (o j)) ≤ K * μ ^ k)
    (hc : ∀ i j, μ < ‖c j - y i‖) (hs : n (∑ i, z i 0 - ∑ j, o j) ≤ 0) (i : Fin q) : n (z i 0) ≤ 0 := by
  haveI : Nonempty (Fin q) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => n (z i 0)
  obtain ⟨P, hP⟩ := exists_approximate_indicators_of_far hμ G hG
  obtain ⟨N0, hN0⟩ := eventually_isDiscPartSeminormFamily hμ hP hu hA (κ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N1, hN1⟩ := exists_forall_one_div_nat_add_one_le (e := 1 / 2) (by positivity)
  have F := hN0 (max N0 N1) (le_max_left _ _)
  have e1 := hN1 (max N0 N1) (le_max_right _ _)
  set N := max N0 N1
  set M := n (z i0 0) with hM
  have hM0 : 0 ≤ M := apply_nonneg n _
  have hf : ∀ i, ∀ g ∈ G, μ < ‖g - y i‖ → n.comp (aeval A (P g N)) (z i 0) ≤ 1 / 2 * M := by
    intro i g hg h
    obtain ⟨K, hK⟩ := hz i
    have h1 := discPart_le_of_approximate_orbit F hμ (by norm_num) (by norm_num) (y i) (z i) (hr i) K hK hg h
    linarith [hi0 i]
  have hO : n (∑ j, o j) ≤ M := by
    have h1 := hu (∑ i, z i 0) (-(∑ i, z i 0 - ∑ j, o j))
    rw [map_neg_eq_map, neg_sub, add_sub_cancel] at h1
    exact h1.trans (max_le (seminorm_sum_le_of_ultrametric hu _ _ hM0 fun i _ => hi0 i) (hs.trans hM0))
  have h1 := F.sup (z i0 0) (1 / 2 * M) (by positivity) fun g hg => by
    rcases lt_or_ge μ ‖g - y i0‖ with h | h
    · exact hf i0 g hg h
    have e : z i0 0 = ((∑ i, z i 0 - ∑ j, o j) + ∑ j, o j) + ∑ i ∈ Finset.univ.erase i0, -z i 0 := by
      rw [sub_add_cancel, Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      abel
    rw [e]
    refine (F.ult g _ _).trans (max_le ((F.ult g _ _).trans (max_le ?_ ?_)) ?_)
    · exact ((F.le g hg _).trans hs).trans (by positivity)
    · exact (seminorm_aeval_indicator_sum_le_half hμ hP hu hA c o ho hg (fun j => lt_norm_sub_of_lt_of_norm_sub_le (hc i0 j) h) e1).trans (by linarith)
    · refine seminorm_sum_le_of_ultrametric (F.ult g) _ _ (by positivity) fun i hi => ?_
      rw [map_neg_eq_map]
      exact hf i g hg (lt_norm_sub_of_lt_of_norm_sub_le (hy i i0 (Finset.ne_of_mem_erase hi)) h)
  linarith [hi0 i]

end
end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
