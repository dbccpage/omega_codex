import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.Coeff
import Gln.ForMathlib.NumberTheory.HeckeL.Theorems
import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Basic

open NumberField Finset ArithmeticFunction Filter Complex
open scoped LSeries.notation

namespace Science.PrimeIdealTheorem

open Science.HeckeCharacters
open Science.HeckeL Science.Nagell Science.ZeroFreeRegion

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) →*₀ ℂ}

theorem eq_principal_iff (h : IsRayClassCharacter q χ) :
    χ = principal q ↔ ∀ a, a ≠ ⊥ → IsCoprime a q → χ a = 1 := by
  constructor
  · rintro rfl a h0 h1
    exact ite_eq_left ⟨h0, h1⟩
  · intro H
    ext a
    rcases eq_or_ne a ⊥ with rfl | h0
    · rw [← Ideal.zero_eq_bot, _root_.map_zero, _root_.map_zero]
    by_cases h1 : IsCoprime a q
    · rw [H a h0 h1]; exact (ite_eq_left ⟨h0, h1⟩).symm
    · rw [h.eq_zero a h1]; exact (ite_eq_right fun h => h1 h.2).symm

theorem principal_eq_norm (h : IsRayClassCharacter q χ) (a : Ideal (𝓞 K)) : principal q a = ‖χ a‖ := by
  rcases eq_or_ne a ⊥ with rfl | h0
  · rw [← Ideal.zero_eq_bot, _root_.map_zero, _root_.map_zero]; simp
  by_cases h1 : IsCoprime a q
  · rw [h.norm_eq_one a h0 h1]; exact ite_eq_left ⟨h0, h1⟩
  · rw [h.eq_zero a h1, norm_zero]; exact ite_eq_right fun h => h1 h.2

theorem isHeckeCharacter_mul {σ τ : InfinityType K} {ψ : Ideal (𝓞 K) →*₀ ℂ} (h : IsHeckeCharacter q σ χ)
    (h' : IsHeckeCharacter q τ ψ) : IsHeckeCharacter q (σ + τ) (χ * ψ) where
  norm_eq_one a h0 h1 := by
    change ‖χ a * ψ a‖ = 1
    rw [norm_mul, h.norm_eq_one a h0 h1, h'.norm_eq_one a h0 h1, one_mul]
  eq_zero a h1 := by
    change χ a * ψ a = 0
    rw [h.eq_zero a h1, zero_mul]
  map_span α h0 h1 h2 := by
    change χ _ * ψ _ = _
    rw [h.map_span α h0 h1 h2, h'.map_span α h0 h1 h2, infinityChar_add _ _ (RingOfIntegers.coe_ne_zero_iff.2 h0)]

theorem isRayClassCharacter_mul_self (h : IsRayClassCharacter q χ) : IsRayClassCharacter q (χ * χ) := by
  simpa only [add_zero] using isHeckeCharacter_mul h h

theorem mangoldtCoeff_zero (χ : Ideal (𝓞 K) →*₀ ℂ) : mangoldtCoeff χ 0 = 0 := by
  rw [mangoldtCoeff, idealCoeff_zero, ← Ideal.zero_eq_bot, _root_.map_zero, zero_mul]

open scoped Classical in
theorem mangoldtCoeff_eq_sum (χ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : mangoldtCoeff χ n =
    ∑ a ∈ (idealsUpTo K n).filter (fun a => Ideal.absNorm a = n), χ a * (idealMangoldt a : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mangoldtCoeff_zero]
    refine (sum_eq_zero fun a ha => ?_).symm
    rw [Ideal.absNorm_eq_zero_iff.1 (mem_filter.1 ha).2, ← Ideal.zero_eq_bot, _root_.map_zero, zero_mul]
  · exact idealCoeff_eq_sum _ hn le_rfl

theorem norm_mangoldtCoeff_le (h : ∀ a, ‖χ a‖ ≤ 1) (n : ℕ) :
    ‖mangoldtCoeff χ n‖ ≤ Module.finrank ℚ K * vonMangoldt n := by
  classical
  rw [mangoldtCoeff_eq_sum]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun a _ => ?_)
    (sum_idealMangoldt_le _ fun a ha => (mem_filter.1 ha).2))
  rw [norm_mul, norm_real, Real.norm_of_nonneg (idealMangoldt_nonneg a)]
  exact mul_le_of_le_one_left (idealMangoldt_nonneg a) (h a)

private theorem lSeriesSummable_mangoldtCoeff (h : ∀ a, ‖χ a‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mangoldtCoeff χ) s := by
  refine ((LSeriesSummable_vonMangoldt hs).smul (Module.finrank ℚ K : ℂ)).norm.of_norm_bounded fun n => ?_
  refine LSeries.norm_term_le s ((norm_mangoldtCoeff_le h n).trans (le_of_eq ?_))
  simp [abs_of_nonneg vonMangoldt_nonneg]

private theorem abscissa_idealCoeff_le (h : ∀ a, ‖χ a‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (idealCoeff χ) ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy =>
    lSeriesSummable_idealCoeff h (by simpa using hy)

theorem lSeries_idealCoeff_eq_exp_of_norm_le (h : ∀ a, ‖χ a‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (idealCoeff χ) s = exp (LSeries (fun n => mangoldtCoeff χ n / (Real.log n : ℂ)) s) := by
  refine eq_exp_of_hasDerivAt (norm_mangoldtCoeff_le h) (fun s hs => ?_) ?_ hs
  · have := LSeries_hasDerivAt (s := s) ((abscissa_idealCoeff_le h).trans_lt (by exact_mod_cast hs))
    rwa [← convolution_mangoldtCoeff, LSeries_convolution' (lSeriesSummable_mangoldtCoeff h hs)
      (lSeriesSummable_idealCoeff h hs), ← neg_mul] at this
  · have := LSeries.tendsto_atTop ((abscissa_idealCoeff_le h).trans_lt (EReal.coe_lt_top _))
    rwa [idealCoeff_one, ← Ideal.one_eq_top, map_one] at this

theorem lSeries_idealCoeff_eq_exp (h : IsRayClassCharacter q χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (idealCoeff χ) s = exp (LSeries (fun n => mangoldtCoeff χ n / (Real.log n : ℂ)) s) :=
  lSeries_idealCoeff_eq_exp_of_norm_le (HeckeL.norm_le_one h) hs

private theorem eventually_growth {E : ℂ → ℂ} {A : ℕ} {C : ℝ} (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖E s‖ ≤ C * (‖s‖ + 2) ^ A) :
    ∀ᶠ B : ℝ in atTop, ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → ‖E s‖ ≤ (1 * (|s.im| + 2)) ^ B := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  filter_upwards [eventually_ge_atTop ((k + 2 * A : ℕ) : ℝ)] with B hB s h1 h2
  have h0 := abs_nonneg s.im
  have h3 : ‖s‖ + 2 ≤ (|s.im| + 2) ^ 2 := by
    have := norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at this
    nlinarith
  calc _ ≤ C * (‖s‖ + 2) ^ A := h s h1.le
    _ ≤ (|s.im| + 2) ^ k * ((|s.im| + 2) ^ 2) ^ A := by
        gcongr
        exact hk.le.trans (by gcongr; linarith)
    _ = (|s.im| + 2) ^ ((k + 2 * A : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_add, pow_mul]
    _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hB

private theorem analyticOnNhd_of_differentiableOn {E : ℂ → ℂ} (h : DifferentiableOn ℂ E {s | 0 < s.re}) :
    AnalyticOnNhd ℂ E {s | (1 / 2 : ℝ) < s.re} :=
  (h.analyticOnNhd (isOpen_lt continuous_const continuous_re)).mono fun s hs => by
    have : (1 / 2 : ℝ) < s.re := hs
    change 0 < s.re
    linarith

theorem isLFunction_heckeE (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) : ∀ᶠ A : ℝ in atTop,
    IsLFunction (1 / 2) A (Module.finrank ℚ K) 1 1 (heckeE χ) (mangoldtCoeff χ) := by
  obtain ⟨A, hA⟩ := norm_heckeE_le hq h
  obtain ⟨C, -, hC⟩ := hA (1 / 2) (by norm_num)
  filter_upwards [eventually_growth hC] with B hB
  refine ⟨le_rfl, le_rfl, analyticOnNhd_of_differentiableOn (differentiableOn_heckeE hq h), hB,
    norm_mangoldtCoeff_le (HeckeL.norm_le_one h), fun s hs => ?_⟩
  rw [heckeE_eq (by rintro rfl; simp at hs), heckeL_eq_lSeries hq h hs, lSeries_idealCoeff_eq_exp h hs, pow_one]

theorem isLFunction_heckeL (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q) :
    ∀ᶠ A : ℝ in atTop, IsLFunction (1 / 2) A (Module.finrank ℚ K) 1 0 (heckeL χ) (mangoldtCoeff χ) := by
  obtain ⟨A, hA⟩ := norm_heckeL_le hq h hχ
  obtain ⟨C, -, hC⟩ := hA (1 / 2) (by norm_num)
  filter_upwards [eventually_growth hC] with B hB
  refine ⟨le_rfl, zero_le_one, analyticOnNhd_of_differentiableOn (differentiableOn_heckeL hq h hχ), hB,
    norm_mangoldtCoeff_le (HeckeL.norm_le_one h), fun s hs => ?_⟩
  rw [heckeL_eq_lSeries hq h hs, lSeries_idealCoeff_eq_exp h hs, pow_zero, one_mul]

end Science.PrimeIdealTheorem
