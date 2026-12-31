import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.LFunction
import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.Landau
import Gln.ForMathlib.NumberTheory.Nagell.Theorems

open NumberField Finset Filter Complex
open scoped LSeries.notation ComplexOrder

namespace Science.PrimeIdealTheorem

open Science.HeckeCharacters
open Science.HeckeL Science.Nagell

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) →*₀ ℂ}

omit [NumberField K] in
theorem char_eq_of_mul_self (h : χ * χ = principal q) (a : Ideal (𝓞 K)) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  classical
  have e : χ a * χ a = if a ≠ ⊥ ∧ IsCoprime a q then 1 else 0 := DFunLike.congr_fun h a
  split_ifs at e
  · exact Or.inr (mul_self_eq_one_iff.1 e)
  · exact Or.inl (mul_self_eq_zero.1 e)

omit [NumberField K] in
theorem principal_top {a : Ideal (𝓞 K)} (h : a ≠ ⊥) : principal (⊤ : Ideal (𝓞 K)) a = 1 :=
  ite_eq_left ⟨h, by rw [← Ideal.one_eq_top]; exact isCoprime_one_right⟩

open scoped Classical in
private theorem sum_prime_le_sum_term (h : χ * χ = principal q) {x : ℝ} (hx : 1 ≤ x) :
    ((∑ P ∈ (idealsUpTo K x).filter (fun P => P.IsPrime), Real.log (Ideal.absNorm P) / Ideal.absNorm P : ℝ) : ℂ) ≤
      ∑ n ∈ Icc 1 ⌊x ^ 2⌋₊, (mangoldtCoeff (principal (⊤ : Ideal (𝓞 K))) n + mangoldtCoeff χ n) *
        (n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) := by
  simp only [add_mul, sum_add_distrib, mangoldtCoeff]
  rw [sum_idealCoeff_mul _ _ (by positivity), sum_idealCoeff_mul _ _ (by positivity), ← sum_add_distrib]
  set S := (idealsUpTo K x).filter (fun P => P.IsPrime) with hS
  have hP : ∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) ≤ x := fun P hP =>
    ⟨(mem_idealsUpTo_iff.1 (mem_filter.1 hP).1).1, (mem_filter.1 hP).2, (mem_idealsUpTo_iff.1 (mem_filter.1 hP).1).2⟩
  have hinj : Set.InjOn (fun P : Ideal (𝓞 K) => P ^ 2) S := fun P h1 Q h2 e => by
    have := congrArg Ideal.radical e
    rwa [Ideal.radical_pow _ two_ne_zero, Ideal.radical_pow _ two_ne_zero, (hP P h1).2.1.radical,
      (hP Q h2).2.1.radical] at this
  have hsub : S.image (fun P => P ^ 2) ⊆ idealsUpTo K (x ^ 2) := by
    intro a ha
    obtain ⟨P, h1, rfl⟩ := mem_image.1 ha
    refine mem_idealsUpTo_iff.2 ⟨pow_ne_zero _ (hP P h1).1, ?_⟩
    rw [map_pow, Nat.cast_pow]
    gcongr
    exact (hP P h1).2.2
  have hw : ∀ n : ℕ, (n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := fun n => by
    rw [ofReal_cpow (Nat.cast_nonneg n)]; simp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => ?_)
  · rw [sum_image hinj, ofReal_sum]
    refine sum_le_sum fun P h1 => ?_
    obtain ⟨h2, h3, -⟩ := hP P h1
    have h4 := absNorm_pos h2
    have e : ((Ideal.absNorm (P ^ 2) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (Ideal.absNorm P : ℝ)⁻¹ := by
      rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul h4.le]
      norm_num [Real.rpow_neg_one]
    rw [principal_top (pow_ne_zero _ h2), idealMangoldt_pow h3 h2 two_ne_zero, hw, e, one_mul, ← ofReal_mul,
      ← div_eq_mul_inv, le_add_iff_nonneg_right]
    refine mul_nonneg (mul_nonneg ?_ (zero_le_real.2 (Real.log_natCast_nonneg _))) (zero_le_real.2 (by positivity))
    rw [map_pow]
    rcases char_eq_of_mul_self h P with e | e | e <;> simp [e]
  · rw [principal_top (mem_idealsUpTo_iff.1 ha).1, hw, ← add_mul, ← add_mul]
    refine mul_nonneg (mul_nonneg ?_ (zero_le_real.2 (idealMangoldt_nonneg _))) (zero_le_real.2 (by positivity))
    rcases char_eq_of_mul_self h a with e | e | e <;> norm_num [e]

private theorem mangoldtCoeff_add_nonneg (h : χ * χ = principal q) (n : ℕ) :
    0 ≤ mangoldtCoeff (principal (⊤ : Ideal (𝓞 K))) n + mangoldtCoeff χ n := by
  rw [mangoldtCoeff_eq_sum, mangoldtCoeff_eq_sum, ← sum_add_distrib]
  refine sum_nonneg fun a ha => ?_
  rw [principal_top (mem_idealsUpTo_iff.1 (mem_filter.1 ha).1).1, ← add_mul]
  refine mul_nonneg ?_ (zero_le_real.2 (idealMangoldt_nonneg _))
  rcases char_eq_of_mul_self h a with e | e | e <;> norm_num [e]

private theorem toArithmeticFunction_mul (χ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) :
    (toArithmeticFunction (mangoldtCoeff χ) * toArithmeticFunction (idealCoeff χ)) n =
      log n * toArithmeticFunction (idealCoeff χ) n := by
  have := congrFun (convolution_mangoldtCoeff χ) n
  rw [LSeries.convolution] at this
  rw [this, LSeries.logMul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [toArithmeticFunction, hn]

theorem heckeL_one_ne_zero_of_mul_self (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q)
    (h2 : χ * χ = principal q) : heckeL χ 1 ≠ 0 := by
  intro h0
  set ψ := principal (⊤ : Ideal (𝓞 K)) with hψ
  have hp : IsRayClassCharacter ⊤ ψ := isRayClassCharacter_principal _
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have ho1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  set F : ℂ → ℂ := fun s => heckeE ψ s * dslope (heckeL χ) 1 s with hF
  have hFd : DifferentiableOn ℂ F {s | 0 < s.re} := (differentiableOn_heckeE top_ne_bot hp).mul
    ((differentiableOn_dslope (ho.mem_nhds (by simp))).2 (differentiableOn_heckeL hq h hχ))
  set r := idealCoeff ψ ⍟ idealCoeff χ with hr
  have hrs : ∀ s : ℂ, 1 < s.re → LSeriesSummable r s := fun s hs =>
    (lSeriesSummable_idealCoeff (HeckeL.norm_le_one hp) hs).convolution (lSeriesSummable_idealCoeff (HeckeL.norm_le_one h) hs)
  have hab : LSeries.abscissaOfAbsConv r ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => hrs y (by simpa using hy)
  have hFe : ∀ s : ℂ, 1 < s.re → F s = LSeries r s := fun s hs => by
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    have hs2 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    rw [hr, LSeries_convolution' (lSeriesSummable_idealCoeff (HeckeL.norm_le_one hp) hs)
      (lSeriesSummable_idealCoeff (HeckeL.norm_le_one h) hs), ← heckeL_eq_lSeries top_ne_bot hp hs,
      ← heckeL_eq_lSeries hq h hs, hF]
    simp only
    rw [heckeE_eq hs1, dslope_of_ne _ hs1, slope_def_field, h0, sub_zero]
    field_simp
  set c := toArithmeticFunction (mangoldtCoeff ψ) + toArithmeticFunction (mangoldtCoeff χ) with hc
  set R := toArithmeticFunction (idealCoeff ψ) * toArithmeticFunction (idealCoeff χ) with hR
  have hcn : ∀ n, c n = mangoldtCoeff ψ n + mangoldtCoeff χ n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mangoldtCoeff_zero]
    · rw [hc, ArithmeticFunction.add_apply]; simp [toArithmeticFunction, hn]
  have hc0 : ∀ n, 0 ≤ c n := fun n => hcn n ▸ mangoldtCoeff_add_nonneg h2 n
  have hmul : ∀ n : ℕ, (c * R) n = log n * R n :=
    add_mul_mul_apply (toArithmeticFunction_mul ψ) (toArithmeticFunction_mul χ)
  have hR1 : R 1 = 1 := by
    rw [hR, ArithmeticFunction.mul_apply_one]
    simp [toArithmeticFunction, idealCoeff_one, ← Ideal.one_eq_top]
  have hle : ∀ n, c n ≤ LSeries.logMul r n := le_of_mul_apply hmul hR1 hc0
  have key := sum_term_le_of_eqOn_lSeries (a := LSeries.logMul r) (F := fun s => -deriv F s)
    (fun n => (hc0 n).trans (hle n))
    (fun s hs => LSeriesSummable_logMul_of_lt_re (hab.trans_lt (by exact_mod_cast hs)))
    (hFd.deriv ho).neg (fun s hs => ?_) (σ := 1 / 2) (by norm_num) (by norm_num)
  · obtain ⟨C, hC⟩ := sum_log_absNorm_div K
    set B := (-deriv F ((1 / 2 : ℝ) : ℂ)).re with hB
    have hx : 1 ≤ Real.exp (|B + C| + 1) := Real.one_le_exp (by positivity)
    have h3 := (sum_prime_le_sum_term h2 hx).trans (le_trans (sum_le_sum fun n hn => ?_) (key _))
    · have h4 := (Complex.le_def.1 h3).1
      have h5 := (abs_le.1 (hC _ hx)).1
      rw [ofReal_re, ← hB] at h4
      rw [Real.log_exp] at h5
      linarith [le_abs_self (B + C)]
    · have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, ← hcn, cpow_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hle n) (inv_natCast_cpow_ofReal_pos hn0 _).le
  · have : F =ᶠ[nhds s] LSeries r := eventually_of_mem (ho1.mem_nhds hs) hFe
    rw [this.deriv_eq, LSeries_deriv (hab.trans_lt (by exact_mod_cast hs)), neg_neg]

end Science.PrimeIdealTheorem
