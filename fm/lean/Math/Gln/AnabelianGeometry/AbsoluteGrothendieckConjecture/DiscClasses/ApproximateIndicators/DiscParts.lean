import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.ApproximateOrbits

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
open scoped Classical
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ}
  {G : Finset CC} {P : CC → ℕ → CC[X]}

theorem discGaussNorm_indicator_le_one_of_mem (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {γ : CC} (hγ : γ ∈ G) (N : ℕ) {g : CC} (hg : g ∈ G) : discGaussNorm g μ (P γ N) ≤ 1 := by
  refine (discGaussNorm_le_of_sub hμ g _ (if γ = g then 1 else 0)).trans
    (max_le ((hP γ hγ g hg N).trans (one_div_nat_add_one_le_one N)) ?_)
  split_ifs
  · exact (discGaussNorm_one hμ g).le
  · rw [discGaussNorm_zero₂ hμ]; exact zero_le_one

theorem discGaussNorm_indicator_sub_one_mul_le (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {γ : CC} (hγ : γ ∈ G) (N : ℕ) {g : CC} (hg : g ∈ G) :
    discGaussNorm g μ ((P γ N - 1) * P γ N) ≤ 1 / (N + 1) := by
  have h1 := hP γ hγ g hg N
  have h2 := discGaussNorm_indicator_le_one_of_mem hμ hP hγ N hg
  have h3 : discGaussNorm g μ (P γ N - 1) ≤ 1 :=
    (discGaussNorm_sub hμ _ _ _).trans (max_le h2 (discGaussNorm_one hμ g).le)
  have h4 := discGaussNorm_nonneg₃ hμ g (P γ N)
  have h5 := discGaussNorm_nonneg₃ hμ g (P γ N - 1)
  rw [discGaussNorm_mul₂ hμ]
  by_cases he : γ = g
  · rw [if_pos he] at h1; nlinarith
  · rw [if_neg he, sub_zero] at h1; nlinarith

variable {W : Type} [AddCommGroup W] [Module CC W]

omit [IsUltrametricDist CC] in
theorem seminorm_sum_le_of_ultrametric {n : Seminorm CC W} (hu : ∀ x y : W, n (x + y) ≤ max (n x) (n y)) {ι : Type} (s : Finset ι)
    (f : ι → W) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, n (f i) ≤ t) : n (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem eventually_isDiscPartSeminormFamily (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {n : Seminorm CC W} (hu : ∀ x y : W, n (x + y) ≤ max (n x) (n y)) {A : Module.End CC W}
    (hA : ∀ (Q : CC[X]) (B : ℝ) (x : W), 0 ≤ B → PLe G μ Q B → n (aeval A Q x) ≤ B * n x)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → isDiscPartSeminormFamily n (fun g => n.comp (aeval A (P g N))) A G μ κ := by
  set B : ℝ := ∑ γ ∈ G, ∑ g ∈ G, discGaussNorm g μ (X - C γ) with hB
  have hB1 : ∀ γ ∈ G, ∀ g ∈ G, discGaussNorm g μ (X - C γ) ≤ B := fun γ hγ g hg =>
    (Finset.single_le_sum (f := fun g => discGaussNorm g μ (X - C γ))
      (fun g _ => discGaussNorm_nonneg₃ hμ _ _) hg).trans
    (Finset.single_le_sum (f := fun γ => ∑ g ∈ G, discGaussNorm g μ (X - C γ))
      (fun γ _ => Finset.sum_nonneg fun g _ => discGaussNorm_nonneg₃ hμ _ _) hγ)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun g _ => discGaussNorm_nonneg₃ hμ _ _
  obtain ⟨N0, hN0⟩ := exists_forall_one_div_nat_add_one_le (e := κ * μ / (B + 1)) (by positivity)
  obtain ⟨N1, hN1⟩ := exists_forall_one_div_nat_add_one_le (e := 1 / 2) (by positivity)
  refine ⟨max N0 N1, fun N hN => ?_⟩
  have e0 := hN0 N (le_of_max_le_left hN)
  have e1 := hN1 N (le_of_max_le_right hN)
  have e2 : (0 : ℝ) < 1 / (N + 1) := by positivity
  have e3 : B * (1 / (N + 1)) ≤ κ * μ := by
    rw [le_div_iff₀ (by positivity)] at e0; nlinarith
  refine ⟨fun g x y => ?_, fun g hg x => ?_, fun g hg x => ?_, fun x t ht h => ?_⟩
  · simp only [Seminorm.comp_apply, map_add]; exact hu _ _
  · simpa using hA (P g N) 1 x zero_le_one
      ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g' hg' => discGaussNorm_indicator_le_one_of_mem hμ hP hg N hg')
  · simp only [Seminorm.comp_apply]
    have e : aeval A (P g N) (A x - g • x) = aeval A ((X - C g) * P g N) (aeval A (P g N) x) +
        aeval A (-((X - C g) * ((P g N - 1) * P g N))) x := by
      have e' : A x - g • x = aeval A (X - C g) x := by simp [Algebra.algebraMap_eq_smul_one]
      rw [e', ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← LinearMap.add_apply,
        ← map_add]
      congr 2; ring
    rw [e]
    refine (hu _ _).trans (max_le_max (hA _ _ _ hμ.le ?_) (hA _ _ _ (by positivity) ?_))
    · refine (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g' hg' => ?_
      rw [discGaussNorm_mul₂ hμ]
      have h4 := discGaussNorm_nonneg₃ hμ g' (P g N)
      by_cases he : g = g'
      · subst he
        rw [discGaussNorm_X_sub_self hμ]
        nlinarith [discGaussNorm_indicator_le_one_of_mem hμ hP hg N hg']
      · have h1 := hP g hg g' hg' N
        rw [if_neg he, sub_zero] at h1
        exact (mul_le_mul (hB1 g hg g' hg') h1 h4 hB0).trans (e3.trans (by nlinarith))
    · refine (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g' hg' => ?_
      rw [discGaussNorm_neg₂ hμ, discGaussNorm_mul₂ hμ]
      exact (mul_le_mul (hB1 g hg g' hg') (discGaussNorm_indicator_sub_one_mul_le hμ hP hg N hg') (discGaussNorm_nonneg₃ hμ _ _) hB0).trans e3
  · have e : x = aeval A (1 - ∑ γ ∈ G, P γ N) x + ∑ γ ∈ G, aeval A (P γ N) x := by
      simp [map_sum, LinearMap.sum_apply]
    have h1 := hu (aeval A (1 - ∑ γ ∈ G, P γ N) x) (∑ γ ∈ G, aeval A (P γ N) x)
    rw [← e] at h1
    have h2 := hA _ _ x e2.le (polyBoundOnDiscs_one_sub_sum_indicator hμ hP N)
    have h3 := seminorm_sum_le_of_ultrametric hu G (fun γ => aeval A (P γ N) x) ht h
    have h4 := apply_nonneg n x
    rcases le_max_iff.1 h1 with h5 | h5
    · nlinarith
    · linarith

end
end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
