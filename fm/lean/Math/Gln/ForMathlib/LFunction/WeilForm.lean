import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open Function MeasureTheory Set

namespace ExplicitFormula

variable {κ G : Type*} [Fintype κ] [Fintype G] [Group G]

noncomputable def correlation (f : κ → ℝ → ℝ) (e : Equiv.Perm κ) (m : ℝ) : ℝ :=
  ∑ k, ∫ μ in Ioi (0 : ℝ), f k (m * μ) * f (e k) μ

noncomputable def primeSide (Λ : G → ℕ → ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ σ, ∑' m : ℕ, Λ σ m * correlation f (.mulLeft σ) m

noncomputable def degreeProduct (f : κ → ℝ → ℝ) : ℝ :=
  (∑ k, ∫ μ in Ioi (0 : ℝ), f k μ) * ∑ k, ∫ μ in Ioi (0 : ℝ), f k μ / μ

theorem primeSide_le_sum {Λ : G → ℕ → ℝ} (hΛ : ∀ σ m, 0 ≤ Λ σ m) {f g : G → ℝ → ℝ} {A : ℝ} {B : ℕ}
    (nonneg : ∀ τ μ, 0 ≤ g τ μ) (le : ∀ τ μ, g τ μ ≤ f τ μ) (bounded : ∀ τ μ, f τ μ ≤ A)
    (measurable : ∀ τ, Measurable (f τ)) (supp : ∀ τ, support (f τ) ⊆ Ioc 1 (B : ℝ)) :
    primeSide Λ g ≤ ∑ σ, ∑ m ∈ Finset.Iic B, Λ σ m * correlation f (.mulLeft σ) m := by
  have f_nonneg (τ μ) : 0 ≤ f τ μ := (nonneg τ μ).trans (le τ μ)
  have norm_le (τ μ) : ‖f τ μ‖ ≤ A := (abs_of_nonneg (f_nonneg τ μ)).trans_le (bounded τ μ)
  have integrable (τ) : Integrable (f τ) :=
    (integrableOn_iff_integrable_of_support_subset (supp τ)).1 <| Measure.integrableOn_of_bounded
      measure_Ioc_lt_top.ne (measurable τ).aestronglyMeasurable (.of_forall (norm_le τ))
  have product (τ τ') (m : ℝ) : Integrable fun μ => f τ (m * μ) * f τ' μ := (integrable τ').bdd_mul
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => norm_le ..)
  have mono (e) (m : ℝ) : correlation g e m ≤ correlation f e m := Finset.sum_le_sum fun τ _ =>
    integral_mono_of_nonneg (.of_forall fun μ => mul_nonneg (nonneg ..) (nonneg ..))
      (product ..).integrableOn
      (.of_forall fun μ => mul_le_mul (le ..) (le ..) (nonneg ..) (f_nonneg ..))
  have mem {τ μ} (ne : g τ μ ≠ 0) : μ ∈ Ioc 1 (B : ℝ) :=
    supp τ (((nonneg τ μ).lt_of_ne' ne).trans_le (le τ μ)).ne'
  have vanishes (e) (m : ℕ) (large : m ∉ Finset.Iic B) : correlation g e m = 0 := by
    have zero (τ τ' μ) : g τ (m * μ) * g τ' μ = 0 := by
      contrapose! large
      have m_le := calc (m : ℝ)
        _ ≤ m * μ := le_mul_of_one_le_right m.cast_nonneg (mem (right_ne_zero_of_mul large)).1.le
        _ ≤ B := (mem (left_ne_zero_of_mul large)).2
      simpa using m_le
    simp [correlation, zero]
  refine Finset.sum_le_sum fun σ _ => ?_
  grw [tsum_eq_sum (s := .Iic B) (by simp +contextual [vanishes]), mono]
  exact hΛ σ _

end ExplicitFormula
