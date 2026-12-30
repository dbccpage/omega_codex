import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.UnionsOfDiscs

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
open scoped Classical
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ}

theorem one_div_nat_add_one_le_one (N : ℕ) : (1 : ℝ) / (N + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

theorem exists_forall_one_div_nat_add_one_le {e : ℝ} (he : 0 < e) : ∃ N0 : ℕ, ∀ N, N0 ≤ N → (1 : ℝ) / (N + 1) ≤ e := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / e)
  refine ⟨N0, fun N hN => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 1 / e * e = 1 := by field_simp
  nlinarith

theorem exists_approximate_indicators_of_far (hμ : 0 < μ) (G : Finset CC) (hG : AbsoluteGrothendieck.DiscClassDeformation.Far G μ) :
    ∃ P : CC → ℕ → CC[X], ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ,
      discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1) := by
  classical
  have hex : ∀ (γ : CC) (N : ℕ), ∃ Q : CC[X], γ ∈ G →
      PLe {γ} μ (Q - 1) (1 / (N + 1)) ∧ PLe (G.erase γ) μ Q (1 / (N + 1)) := by
    intro γ N
    by_cases hγ : γ ∈ G
    · obtain ⟨Q, h1, h2⟩ := exists_polynomial_approx_indicator hμ {γ} (G.erase γ) (1 / (N + 1)) (by
        intro a ha b hb
        rw [Finset.mem_singleton] at ha; subst ha
        exact hG a hγ b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm)
        (by positivity)
      exact ⟨Q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hγ⟩
  choose P hP using hex
  refine ⟨P, fun γ hγ γ0 hγ0 N => ?_⟩
  obtain ⟨h1, h2⟩ := hP γ N hγ
  by_cases he : γ = γ0
  · subst he
    rw [if_pos rfl]
    exact (polyBoundOnDiscs_singleton_iff hμ γ _ _).1 h1
  · rw [if_neg he, sub_zero]
    exact (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).1 h2 γ0 (Finset.mem_erase.2 ⟨Ne.symm he, hγ0⟩)

variable {G : Finset CC} {P : CC → ℕ → CC[X]}

theorem discGaussNorm_indicator_self_le_one (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {γ : CC} (hγ : γ ∈ G) (N : ℕ) : discGaussNorm γ μ (P γ N) ≤ 1 := by
  have h := hP γ hγ γ hγ N
  rw [if_pos rfl] at h
  exact (discGaussNorm_le_of_sub hμ γ _ 1).trans
    (max_le (h.trans (one_div_nat_add_one_le_one N)) (discGaussNorm_one hμ γ).le)

theorem polyBoundOnDiscs_one_sub_sum_indicator (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    (N : ℕ) : PLe G μ (1 - ∑ γ ∈ G, P γ N) (1 / (N + 1)) := by
  classical
  rw [polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ]
  intro γ0 hγ0
  have h1 : (1 : CC[X]) - ∑ γ ∈ G, P γ N = -∑ γ ∈ G, (P γ N - if γ = γ0 then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' G γ0 (fun _ => (1 : CC[X])), if_pos hγ0]
    ring
  rw [h1, discGaussNorm_neg₂ hμ]
  exact discGaussNorm_sum hμ _ _ _ (by positivity) fun γ hγ => hP γ hγ γ0 hγ0 N

theorem cauchyCondition_approximate_indicator (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {γ : CC} (hγ : γ ∈ G) : AbsoluteGrothendieck.DiscClassDeformation.CauchyCondition fun ε N N' => PLe G μ (P γ N - P γ N') ε := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_forall_one_div_nat_add_one_le hε
  refine ⟨N0, fun N N' hN hN' => (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun γ0 hγ0 => ?_⟩
  have e : P γ N - P γ N' = (P γ N - if γ = γ0 then 1 else 0) - (P γ N' - if γ = γ0 then 1 else 0) := by ring
  rw [e]
  exact (discGaussNorm_sub hμ _ _ _).trans (max_le ((hP γ hγ γ0 hγ0 N).trans (hN0 N hN))
    ((hP γ hγ γ0 hγ0 N').trans (hN0 N' hN')))

theorem derivative_approximate_indicator_small (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {γ : CC} (hγ : γ ∈ G) : AbsoluteGrothendieck.DiscClassDeformation.EventuallyForAllEpsilon fun ε N => PLe G μ (derivative (P γ N)) ε := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_forall_one_div_nat_add_one_le (mul_pos hε hμ)
  refine ⟨N0, fun N hN => (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun γ0 hγ0 => ?_⟩
  have e : derivative (P γ N) = derivative (P γ N - if γ = γ0 then 1 else 0) := by
    split_ifs <;> simp
  rw [e]
  refine (discGaussNorm_derivative_le hμ _ _).trans ?_
  rw [div_le_iff₀ hμ]
  exact (hP γ hγ γ0 hγ0 N).trans (hN0 N hN)

theorem exists_bound_X_sub_C_pow_mul_indicator (hμ : 0 < μ)
    (hP : ∀ γ ∈ G, ∀ γ0 ∈ G, ∀ N : ℕ, discGaussNorm γ0 μ (P γ N - if γ = γ0 then 1 else 0) ≤ 1 / (N + 1))
    {γ : CC} (hγ : γ ∈ G) (k : ℕ) :
    ∃ Bk : ℝ, 0 ≤ Bk ∧ PLe G μ ((X - C γ) ^ k) Bk ∧ ∀ N : ℕ,
      PLe G μ ((X - C γ) ^ k * P γ N) (max (μ ^ k) (Bk * (1 / (N + 1)))) := by
  classical
  refine ⟨∑ g ∈ G, discGaussNorm g μ ((X - C γ) ^ k),
    Finset.sum_nonneg fun g _ => discGaussNorm_nonneg₃ hμ _ _, ?_, fun N => ?_⟩
  · exact (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g hg => Finset.single_le_sum
      (f := fun g => discGaussNorm g μ ((X - C γ) ^ k)) (fun g _ => discGaussNorm_nonneg₃ hμ _ _) hg
  · rw [polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ]
    intro g hg
    rw [discGaussNorm_mul₂ hμ]
    by_cases he : γ = g
    · subst he
      rw [discGaussNorm_pow hμ, discGaussNorm_X_sub_self hμ]
      refine le_max_of_le_left ?_
      calc μ ^ k * discGaussNorm γ μ (P γ N) ≤ μ ^ k * 1 := by
            gcongr; exact discGaussNorm_indicator_self_le_one hμ hP hγ N
        _ = μ ^ k := mul_one _
    · refine le_max_of_le_right ?_
      have h1 := hP γ hγ g hg N
      rw [if_neg he, sub_zero] at h1
      have h2 : discGaussNorm g μ ((X - C γ) ^ k) ≤ ∑ g ∈ G, discGaussNorm g μ ((X - C γ) ^ k) :=
        Finset.single_le_sum (f := fun g => discGaussNorm g μ ((X - C γ) ^ k))
          (fun g _ => discGaussNorm_nonneg₃ hμ _ _) hg
      exact mul_le_mul h2 h1 (discGaussNorm_nonneg₃ hμ _ _)
        (Finset.sum_nonneg fun g _ => discGaussNorm_nonneg₃ hμ _ _)

end
end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
