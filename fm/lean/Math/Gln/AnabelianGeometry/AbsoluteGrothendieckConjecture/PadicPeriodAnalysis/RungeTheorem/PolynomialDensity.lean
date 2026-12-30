import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.DiscGaussNorms

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

def idempotentNewtonIteration (Q : K[X]) : ℕ → K[X]
  | 0 => Q
  | n + 1 => 3 * idempotentNewtonIteration Q n ^ 2 - 2 * idempotentNewtonIteration Q n ^ 3

section gauss

variable {μ : ℝ} (hμ : 0 < μ)
include hμ

theorem discGaussNorm_natCast (c : K) (n : ℕ) : discGaussNorm c μ (n : K[X]) ≤ 1 := by
  rw [← map_natCast C n, discGaussNorm_C hμ]
  exact IsUltrametricDist.norm_natCast_le_one K n

theorem discGaussNorm_three_sub (c : K) (e : K[X]) (he : discGaussNorm c μ e ≤ 1) :
    discGaussNorm c μ (3 - 2 * e) ≤ 1 := by
  refine (discGaussNorm_sub hμ _ _ _).trans (max_le ?_ ?_)
  · exact_mod_cast discGaussNorm_natCast hμ c 3
  · rw [discGaussNorm_mul₂ hμ]
    have h2 : discGaussNorm c μ (2 : K[X]) ≤ 1 := by exact_mod_cast discGaussNorm_natCast hμ c 2
    calc discGaussNorm c μ 2 * discGaussNorm c μ e ≤ 1 * 1 :=
          mul_le_mul h2 he (discGaussNorm_nonneg₃ hμ _ _) zero_le_one
      _ = 1 := one_mul 1

theorem discGaussNorm_two_add (c : K) (e : K[X]) (he : discGaussNorm c μ e ≤ 1) :
    discGaussNorm c μ (2 * e + 1) ≤ 1 := by
  refine (discGaussNorm_add hμ _ _ _).trans (max_le ?_ (discGaussNorm_one hμ c).le)
  rw [discGaussNorm_mul₂ hμ]
  have h2 : discGaussNorm c μ (2 : K[X]) ≤ 1 := by exact_mod_cast discGaussNorm_natCast hμ c 2
  calc discGaussNorm c μ 2 * discGaussNorm c μ e ≤ 1 * 1 :=
        mul_le_mul h2 he (discGaussNorm_nonneg₃ hμ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem idempotentNewtonIteration_step0 (c : K) (e : K[X]) {t : ℝ} (ht : t ≤ 1)
    (he : discGaussNorm c μ e ≤ t) : discGaussNorm c μ (3 * e ^ 2 - 2 * e ^ 3) ≤ t ^ 2 := by
  rw [show 3 * e ^ 2 - 2 * e ^ 3 = e ^ 2 * (3 - 2 * e) by ring, discGaussNorm_mul₂ hμ,
    discGaussNorm_pow hμ]
  have h1 := discGaussNorm_three_sub hμ c e (he.trans ht)
  calc discGaussNorm c μ e ^ 2 * discGaussNorm c μ (3 - 2 * e) ≤ t ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ (discGaussNorm_nonneg₃ hμ _ _) he 2) h1
          (discGaussNorm_nonneg₃ hμ _ _) (by positivity)
    _ = t ^ 2 := mul_one _

theorem idempotentNewtonIteration_step1 (c : K) (e : K[X]) {t : ℝ} (ht : t ≤ 1)
    (he : discGaussNorm c μ (e - 1) ≤ t) : discGaussNorm c μ (3 * e ^ 2 - 2 * e ^ 3 - 1) ≤ t ^ 2 := by
  have he1 : discGaussNorm c μ e ≤ 1 :=
    (discGaussNorm_le_of_sub hμ c e 1).trans (max_le (he.trans ht) (discGaussNorm_one hμ c).le)
  rw [show 3 * e ^ 2 - 2 * e ^ 3 - 1 = -((e - 1) ^ 2 * (2 * e + 1)) by ring, discGaussNorm_neg₂ hμ,
    discGaussNorm_mul₂ hμ, discGaussNorm_pow hμ]
  have h1 := discGaussNorm_two_add hμ c e he1
  calc discGaussNorm c μ (e - 1) ^ 2 * discGaussNorm c μ (2 * e + 1) ≤ t ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ (discGaussNorm_nonneg₃ hμ _ _) he 2) h1
          (discGaussNorm_nonneg₃ hμ _ _) (by positivity)
    _ = t ^ 2 := mul_one _

theorem idempotentNewtonIteration_bound (c : K) (Q : K[X]) (b : K[X]) (hb : b = 0 ∨ b = 1) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hQ : discGaussNorm c μ (Q - b) ≤ q) (n : ℕ) :
    discGaussNorm c μ (idempotentNewtonIteration Q n - b) ≤ q ^ (2 ^ n) := by
  induction n with
  | zero => simpa [idempotentNewtonIteration] using hQ
  | succ n ih =>
    have ht : q ^ (2 ^ n) ≤ 1 := pow_le_one₀ hq0 hq1
    rw [pow_succ, pow_mul]
    show discGaussNorm c μ (3 * idempotentNewtonIteration Q n ^ 2 - 2 * idempotentNewtonIteration Q n ^ 3 - b) ≤ _
    rcases hb with rfl | rfl
    · rw [sub_zero] at ih ⊢
      exact idempotentNewtonIteration_step0 hμ c _ ht ih
    · exact idempotentNewtonIteration_step1 hμ c _ ht ih

end gauss

section run

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ι → K) {μ : ℝ} (hμ : 0 < μ)
  (hdisj : ∀ i j, i ≠ j → μ < ‖γ i - γ j‖)
include hμ hdisj

theorem idem_q (i : ι) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ E : ℕ → K[X], ∀ k j,
    discGaussNorm (γ j) μ (E k - if i = j then 1 else 0) ≤ q ^ (2 ^ k) := by
  obtain ⟨Q, q, hq0, hq1, hQi, hQo⟩ := exists_separating_polynomial_discGaussNorm γ hμ hdisj i
  refine ⟨q, hq0, hq1, idempotentNewtonIteration Q, fun k j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    exact idempotentNewtonIteration_bound hμ _ Q 1 (Or.inr rfl) hq0 hq1.le hQi k
  · simp only [hij, if_false]
    exact idempotentNewtonIteration_bound hμ _ Q 0 (Or.inl rfl) hq0 hq1.le
      (by rw [sub_zero]; exact hQo j (Ne.symm hij)) k

theorem exists_polynomial_approx_disc_idempotent (i : ι) : ∃ E : ℕ → K[X], ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ j,
    discGaussNorm (γ j) μ (E k - if i = j then 1 else 0) ≤ ε := by
  obtain ⟨q, hq0, hq1, E, hE⟩ := idem_q γ hμ hdisj i
  refine ⟨E, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually
    (ge_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun k hk j => (hE k j).trans ?_⟩
  calc q ^ (2 ^ k) ≤ q ^ k := pow_le_pow_of_le_one hq0 hq1.le (Nat.lt_two_pow_self).le
    _ ≤ ε := hN k hk

theorem exists_polynomial_discGaussNorm_sub_le (P : ι → K[X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : K[X], ∀ j, discGaussNorm (γ j) μ (Q - P j) ≤ ε := by
  set M : ℝ := 1 + ∑ j, ∑ i, discGaussNorm (γ j) μ (P i) with hM
  have hM0 : ∀ j i, discGaussNorm (γ j) μ (P i) ≤ M := by
    intro j i
    have h1 := Finset.single_le_sum (f := fun i => discGaussNorm (γ j) μ (P i))
      (fun i _ => discGaussNorm_nonneg₃ hμ _ _) (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun j => ∑ i, discGaussNorm (γ j) μ (P i))
      (fun j _ => Finset.sum_nonneg fun i _ => discGaussNorm_nonneg₃ hμ _ _) (Finset.mem_univ j)
    linarith
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j, ∑ i, discGaussNorm (γ j) μ (P i) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => discGaussNorm_nonneg₃ hμ _ _
    linarith
  choose E hE using exists_polynomial_approx_disc_idempotent γ hμ hdisj
  choose N hN using fun i => hE i (ε / M) (div_pos hε hMpos)
  set k := Finset.univ.sup N
  refine ⟨∑ i, E i k * P i, fun j => ?_⟩
  have hsum : ∑ i, E i k * P i - P j = ∑ i, (E i k - if i = j then 1 else 0) * P i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum]
  refine discGaussNorm_sum hμ _ _ _ hε.le fun i _ => ?_
  rw [discGaussNorm_mul₂ hμ]
  have h1 := hN i k (Finset.le_sup (Finset.mem_univ i)) j
  have h1' := h1
  calc discGaussNorm (γ j) μ (E i k - if i = j then 1 else 0) * discGaussNorm (γ j) μ (P i)
      ≤ ε / M * M := mul_le_mul h1' (hM0 j i) (discGaussNorm_nonneg₃ hμ _ _) (by positivity)
    _ = ε := div_mul_cancel₀ ε hMpos.ne'

end run

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
