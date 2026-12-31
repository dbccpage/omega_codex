import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open PowerSeries Filter Topology

noncomputable section

theorem deriv_restricted {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries K} (hf : PowerSeries.IsRestricted ρ f) :
    PowerSeries.IsRestricted ρ (CompatibilityTheory.PowerSeries.derivative K f) := by
  rw [PowerSeries.isRestricted_iff'] at hf ⊢
  have hs : Tendsto (fun n : ℕ => ‖coeff (n + 1) f‖ * ρ ^ (n + 1) * ρ⁻¹) atTop (𝓝 0) := by
    have := (hf.comp (tendsto_add_atTop_nat 1)).mul_const ρ⁻¹
    rw [zero_mul] at this
    exact this
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le n)) (fun n => ?_) hs
  rw [coeff_derivative, norm_mul]
  have h1 : ‖(n : K) + 1‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one K (n + 1)
    push_cast at this
    exact this
  calc ‖coeff (n + 1) f‖ * ‖(n : K) + 1‖ * ρ ^ n ≤ ‖coeff (n + 1) f‖ * 1 * ρ ^ n := by
        gcongr
    _ = ‖coeff (n + 1) f‖ * ρ ^ (n + 1) * ρ⁻¹ := by
        rw [pow_succ]; field_simp

theorem derivative_rescale_exp {K : Type*} [Field K] [CharZero K] (μ : K) :
    CompatibilityTheory.PowerSeries.derivative K (PowerSeries.rescale μ (PowerSeries.exp K)) =
      PowerSeries.C μ * PowerSeries.rescale μ (PowerSeries.exp K) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  have h1 : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [one_div, map_inv₀, map_natCast, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp
  ring

theorem coeff_X_mul_derivative₃ {K : Type*} [CommRing K] (g : PowerSeries K) (n : ℕ) :
    coeff n (X * CompatibilityTheory.PowerSeries.derivative K g) = (n : K) * coeff n g := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem order_eq_of_mul_eulerDerivative_eq {K : Type*} [Field K] [CharZero K] {f g : PowerSeries K} (hf : f ≠ 0)
    (hg : g ≠ 0) (h : f * (X * CompatibilityTheory.PowerSeries.derivative K g) = (X * CompatibilityTheory.PowerSeries.derivative K f) * g) :
    g.order.toNat = f.order.toNat := by
  set a := f.order.toNat
  set b := g.order.toNat
  have ha : coeff a f ≠ 0 := coeff_order hf
  have hb : coeff b g ≠ 0 := coeff_order hg
  have hfa : ∀ i, i < a → coeff i f = 0 := fun i hi => coeff_of_lt_order_toNat i hi
  have hgb : ∀ j, j < b → coeff j g = 0 := fun j hj => coeff_of_lt_order_toNat j hj
  have hL : coeff (a + b) (f * (X * CompatibilityTheory.PowerSeries.derivative K g)) =
      coeff a f * ((b : K) * coeff b g) := by
    rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · rw [coeff_X_mul_derivative₃]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rcases lt_or_ge i a with hi | hi
      · rw [hfa i hi, zero_mul]
      · have hj : j < b := by
          by_contra hj
          push Not at hj
          apply hne
          simp only [Prod.mk.injEq]
          omega
        rw [coeff_X_mul_derivative₃, hgb j hj, mul_zero, mul_zero]
    · intro hn
      exact (hn (by simp)).elim
  have hR : coeff (a + b) ((X * CompatibilityTheory.PowerSeries.derivative K f) * g) =
      ((a : K) * coeff a f) * coeff b g := by
    rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · rw [coeff_X_mul_derivative₃]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rcases lt_or_ge i a with hi | hi
      · rw [coeff_X_mul_derivative₃, hfa i hi, mul_zero, zero_mul]
      · have hj : j < b := by
          by_contra hj
          push Not at hj
          apply hne
          simp only [Prod.mk.injEq]
          omega
        rw [hgb j hj, mul_zero]
    · intro hn
      exact (hn (by simp)).elim
  have key := congrArg (coeff (a + b)) h
  rw [hL, hR] at key
  have h3 : ((b : K) - a) * (coeff a f * coeff b g) = 0 := by linear_combination key
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact_mod_cast sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero ha hb)

theorem exists_eq_C_mul_of_wronskian_eq_zero {K : Type*} [Field K] [CharZero K] {f g : PowerSeries K} (hf : f ≠ 0)
    (h : f * CompatibilityTheory.PowerSeries.derivative K g = CompatibilityTheory.PowerSeries.derivative K f * g) :
    ∃ c : K, g = PowerSeries.C c * f := by
  set a := f.order.toNat with ha_def
  have hfa : coeff a f ≠ 0 := coeff_order hf
  refine ⟨coeff a g / coeff a f, ?_⟩
  by_contra hne
  set c := coeff a g / coeff a f
  have hg2 : g - C c * f ≠ 0 := sub_ne_zero.2 hne
  have hθ : f * (X * CompatibilityTheory.PowerSeries.derivative K (g - C c * f)) =
      (X * CompatibilityTheory.PowerSeries.derivative K f) * (g - C c * f) := by
    simp only [map_sub, Derivation.leibniz, derivative_C, smul_eq_mul]
    linear_combination X * h
  have hord := order_eq_of_mul_eulerDerivative_eq hf hg2 hθ
  have hc := coeff_order hg2
  rw [hord] at hc
  apply hc
  rw [map_sub, coeff_C_mul, div_mul_cancel₀ _ hfa, sub_self]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
