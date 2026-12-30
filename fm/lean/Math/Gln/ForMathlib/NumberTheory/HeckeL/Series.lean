import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Gln.ForMathlib.NumberTheory.HeckeL.Defs

open scoped NumberField
open Ideal Filter Asymptotics

namespace Science.HeckeL

variable {K : Type*} [Field K] [NumberField K]

theorem countable_ideal (K : Type*) [Field K] [NumberField K] : Countable (Ideal (𝓞 K)) := by
  rw [← Set.countable_univ_iff, show (Set.univ : Set (Ideal (𝓞 K))) =
    ⋃ n : ℕ, {a | absNorm a = n} by ext; simp]
  exact Set.countable_iUnion fun n => (finite_setOfPred_absNorm_eq n).countable

private theorem hasSum_idealCoeff (f : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    HasSum (fun a : {a : Ideal (𝓞 K) // absNorm a = n} => f a) (idealCoeff f n) := by
  rw [idealCoeff, finsum_mem_eq_finite_toFinset_sum _ (finite_setOfPred_absNorm_eq n)]
  have := hasSum_subtype_iff_indicator.1 ((finite_setOfPred_absNorm_eq n).toFinset.hasSum f)
  rw [Set.Finite.coe_toFinset] at this
  exact hasSum_subtype_iff_indicator.2 this

theorem summable_absNorm_rpow (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    Summable fun a : Ideal (𝓞 K) => (absNorm a : ℝ) ^ (-σ) := by
  have hfin (n : ℕ) : Finite {a : Ideal (𝓞 K) // absNorm a = n} := finite_setOfPred_absNorm_eq n
  have h1 : LSeriesSummable
      (fun n => ((Nat.card {a : Ideal (𝓞 K) // absNorm a = n} : ℝ) : ℂ)) σ := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ (fun _ => Nat.cast_nonneg _)
      zero_le_one hσ
    have h2 := ((NumberField.Ideal.tendsto_norm_le_div_atTop K).comp
      tendsto_natCast_atTop_atTop).isBigO_one ℝ
    have h3 := h2.mul (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
    simp only [Real.rpow_one, one_mul] at h3 ⊢
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, div_mul_cancel₀ _ this, one_mul, Nat.cast_le, ← Nat.cast_sum,
      Real.norm_natCast]
    refine (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left zero_le_one)).trans ?_
    rw [← Finset.card_preimage_eq_sum_card_image_eq fun k _ => finite_setOfPred_absNorm_eq k]
    simp [Set.coe_eq_subtype]
  rw [← (Equiv.sigmaFiberEquiv fun a : Ideal (𝓞 K) => absNorm a).summable_iff]
  refine (summable_sigma_of_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _).2
    ⟨fun n => Summable.of_finite, ?_⟩
  refine h1.norm.congr fun n => ?_
  have e (a : {a : Ideal (𝓞 K) // absNorm a = n}) :
      ((fun a : Ideal (𝓞 K) => (absNorm a : ℝ) ^ (-σ)) ∘
        Equiv.sigmaFiberEquiv fun a : Ideal (𝓞 K) => absNorm a) ⟨n, a⟩ = (n : ℝ) ^ (-σ) := by
    simp [a.2]
  refine Eq.trans ?_ (tsum_congr e).symm
  rw [tsum_const, LSeries.norm_term_eq]
  split_ifs with hn
  · simp [hn, Real.zero_rpow (show -σ ≠ 0 by linarith)]
  · simp [Real.rpow_neg, div_eq_mul_inv]

theorem hasSum_lSeries_idealCoeff {f : Ideal (𝓞 K) → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hf : Summable fun a : Ideal (𝓞 K) => f a * (absNorm a : ℂ) ^ (-s)) :
    LSeriesHasSum (idealCoeff f) s (∑' a : Ideal (𝓞 K), f a * (absNorm a : ℂ) ^ (-s)) := by
  have h := hf.hasSum
  rw [← (Equiv.sigmaFiberEquiv fun a : Ideal (𝓞 K) => absNorm a).hasSum_iff] at h
  refine h.sigma fun n => ?_
  rw [show LSeries.term (idealCoeff f) s n = idealCoeff f n * (n : ℂ) ^ (-s) by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hs]
    · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]]
  refine (congrArg (HasSum · _) (funext fun a => ?_)).mp
    ((hasSum_idealCoeff f n).mul_right ((n : ℂ) ^ (-s)))
  simp [a.2]

theorem summable_norm_mul_rpow {f : Ideal (𝓞 K) → ℂ} {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) {σ : ℝ}
    (hσ : 1 < σ) : Summable fun a : Ideal (𝓞 K) => ‖f a‖ * (absNorm a : ℝ) ^ (-σ) :=
  ((summable_absNorm_rpow K hσ).mul_left C).of_nonneg_of_le (fun _ => by positivity)
    fun a => mul_le_mul_of_nonneg_right (hf a) (by positivity)

theorem summable_mul_cpow {f : Ideal (𝓞 K) → ℂ} {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) {s : ℂ}
    (hs : 1 < s.re) : Summable fun a : Ideal (𝓞 K) => f a * (absNorm a : ℂ) ^ (-s) := by
  refine .of_norm ((summable_norm_mul_rpow hf hs).congr fun a => ?_)
  rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith), Complex.neg_re]

theorem lSeriesSummable_idealCoeff {f : Ideal (𝓞 K) → ℂ} {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (idealCoeff f) s :=
  (hasSum_lSeries_idealCoeff (by rintro rfl; norm_num at hs)
    (summable_mul_cpow hf hs)).LSeriesSummable

end Science.HeckeL
