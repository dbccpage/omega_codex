import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.RationalUniformizer
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.MultiplicationMatrices
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.NormMain
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.TranscendenceDegree

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_comap_algebraMap_lt_one_iff₂ {E : Type} [Field E] [Algebra E K] (V : ValuationSubring K) (y : E) :
    (V.comap (algebraMap E K)).valuation y < 1 ↔ V.valuation (algebraMap E K y) < 1 := by
  by_cases hy : y = 0
  · simp [hy]
  rw [valuation_lt_one_iff_inv_not_mem₁₀ _ hy, valuation_lt_one_iff_inv_not_mem₁₀ _ ((_root_.map_ne_zero _).2 hy), ValuationSubring.mem_comap, map_inv₀]

theorem valuation_le_iff_div_mem₅ (V : ValuationSubring K) {y t : K} (ht : t ≠ 0) :
    V.valuation y ≤ V.valuation t ↔ y / t ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht))]

theorem aeval_div_mem_iff_rootMultiplicity_le₂ (x : B.HPlace ka K) {a : K} (hta : Transcendental ka a) {c : ka}
    (hac : x.1.valuation (a - algebraMap ka K c) < 1) (P Q : ka[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    aeval a P / aeval a Q ∈ x.1 ↔ Q.rootMultiplicity c ≤ P.rootMultiplicity c := by
  obtain ⟨P1, hP1, hP1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP c
  obtain ⟨Q1, hQ1, hQ1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ c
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
  have hvu0 : x.1.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
  have hv : x.1.valuation (aeval a P / aeval a Q) = x.1.valuation u ^ i * (x.1.valuation u ^ j)⁻¹ := by
    rw [hPe, hQe, map_div₀, map_mul, map_mul, hvP1, hvQ1, mul_one, mul_one, map_pow, map_pow, div_eq_mul_inv]
  rw [← x.1.valuation_le_one_iff, hv]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ : ∃ m, j = i + 1 + m := ⟨j - i - 1, by omega⟩
    rw [hm, pow_add, pow_add, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hvu0), one_mul, pow_one] at h
    have h1 : 1 < (x.1.valuation u)⁻¹ := (one_lt_inv_iff₀).2 ⟨zero_lt_iff.2 hvu0, hac⟩
    have h2 : 1 ≤ (x.1.valuation u ^ m)⁻¹ :=
      (one_le_inv_iff₀).2 ⟨zero_lt_iff.2 (pow_ne_zero _ hvu0), pow_le_one₀ zero_le (le_of_lt hac)⟩
    exact absurd h (not_le.2 (lt_of_lt_of_le h1 (le_mul_of_one_le_right' h2)))
  · intro h
    obtain ⟨m, hm⟩ : ∃ m, i = j + m := ⟨i - j, by omega⟩
    rw [hm, pow_add, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hvu0), one_mul]
    exact pow_le_one₀ zero_le (le_of_lt hac)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
