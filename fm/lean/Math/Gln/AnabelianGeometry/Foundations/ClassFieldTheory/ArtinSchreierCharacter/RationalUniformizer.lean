import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.SumOfTraces
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.Integrality

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem aeval_mem_place_of_mem₃ (x : B.HPlace ka K) {a : K} (ha : a ∈ x.1) (R : ka[X]) : aeval a R ∈ x.1 := by
  induction R using Polynomial.induction_on with
  | C r => rw [aeval_C]; exact x.2.1 r
  | add P Q hP hQ => rw [map_add]; exact x.1.add_mem _ _ hP hQ
  | monomial n r _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact x.1.mul_mem _ _ (x.2.1 r) (x.1.pow_mem ha _)

theorem valuation_aeval_eq_one_of_eval_ne_zero₃ (x : B.HPlace ka K) {a : K} {c : ka} (hac : x.1.valuation (a - algebraMap ka K c) < 1)
    (R : ka[X]) (hR : R.eval c ≠ 0) : x.1.valuation (aeval a R) = 1 := by
  have ha : a ∈ x.1 := by
    have h1 : a - algebraMap ka K c ∈ x.1 := (x.1.valuation_le_one_iff _).1 (le_of_lt hac)
    have := x.1.add_mem _ _ h1 (x.2.1 c)
    rwa [sub_add_cancel] at this
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := R)
  have h2 : aeval a R = algebraMap ka K (R.eval c) + (a - algebraMap ka K c) * aeval a S := by
    have := congrArg (aeval a) hS
    rw [map_sub, aeval_C, map_mul, map_sub, aeval_X, aeval_C] at this
    rw [← this]; ring
  have h3 : x.1.valuation ((a - algebraMap ka K c) * aeval a S) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((x.1.valuation_le_one_iff _).2 (aeval_mem_place_of_mem₃ x ha S))) hac
  rw [h2, Valuation.map_add_eq_of_lt_left _ (by rw [valuation_algebraMap_const_eq_one₁₀ x hR]; exact h3), valuation_algebraMap_const_eq_one₁₀ x hR]

theorem rationalPlaceUniformizer_holds : RationalPlaceUniformizer := by
  intro ka K _ _ _ _ hK a hta c x hac z hz hzv
  by_cases hz0 : z = 0
  · rw [hz0, zero_div]; exact x.1.zero_mem
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ka _).1 hz
  have hQa : aeval a Q ≠ 0 := fun h => hz0 (by rw [h, div_zero])
  have hPa : aeval a P ≠ 0 := fun h => hz0 (by rw [h, zero_div])
  have hP0 : P ≠ 0 := fun h => hPa (by rw [h, map_zero])
  have hQ0 : Q ≠ 0 := fun h => hQa (by rw [h, map_zero])
  obtain ⟨P1, hP1, hP1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 c
  obtain ⟨Q1, hQ1, hQ1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ0 c
  have hP1c : P1.eval c ≠ 0 := fun h => hP1d (dvd_iff_isRoot.2 h)
  have hQ1c : Q1.eval c ≠ 0 := fun h => hQ1d (dvd_iff_isRoot.2 h)
  set i := P.rootMultiplicity c
  set j := Q.rootMultiplicity c
  set u := a - algebraMap ka K c with hudef
  have hu0 : u ≠ 0 := fun h => hta (by
    have : a = algebraMap ka K c := sub_eq_zero.1 h
    rw [this]; exact isAlgebraic_algebraMap c)
  have hPe : aeval a P = u ^ i * aeval a P1 := by
    conv_lhs => rw [hP1]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hQe : aeval a Q = u ^ j * aeval a Q1 := by
    conv_lhs => rw [hQ1]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hvP1 := valuation_aeval_eq_one_of_eval_ne_zero₃ x hac P1 hP1c
  have hvQ1 := valuation_aeval_eq_one_of_eval_ne_zero₃ x hac Q1 hQ1c
  have hQ1a : aeval a Q1 ≠ 0 := fun h => by rw [h, map_zero] at hvQ1; exact zero_ne_one hvQ1
  have hvu0 : x.1.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
  have hij : j < i := by
    by_contra hle
    push Not at hle
    obtain ⟨m, hm⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
    apply absurd hzv
    apply not_lt.2
    rw [hPe, hQe, map_div₀, map_mul, map_mul, hvP1, hvQ1, mul_one, mul_one, map_pow, map_pow, hm,
      pow_add, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hvu0), one_mul]
    exact (one_le_inv_iff₀).2 ⟨zero_lt_iff.2 (pow_ne_zero _ hvu0), pow_le_one₀ zero_le (le_of_lt hac)⟩
  obtain ⟨k, hk⟩ : ∃ k, i = j + 1 + k := ⟨i - j - 1, by omega⟩
  have heq : aeval a P / aeval a Q / u = u ^ k * (aeval a P1 * (aeval a Q1)⁻¹) := by
    rw [hPe, hQe, hk, pow_add, pow_add, pow_one]
    field_simp
  have hux : u ∈ x.1 := (x.1.valuation_le_one_iff _).1 (le_of_lt hac)
  have hinv : (aeval a Q1)⁻¹ ∈ x.1 := (x.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hvQ1, inv_one])
  have hP1m : aeval a P1 ∈ x.1 := (x.1.valuation_le_one_iff _).1 (le_of_eq hvP1)
  rw [heq]
  exact x.1.mul_mem _ _ (x.1.pow_mem hux _) (x.1.mul_mem _ _ hP1m hinv)

theorem artinSchreierReciprocity_of_traceValueAtRationalPlace (hTv : TraceValueAtRationalPlace) : ArtinSchreierReciprocity :=
  artinSchreierReciprocity_of_trace_of_uniformizer traceIntegralAtPlace_holds hTv rationalPlaceUniformizer_holds

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
