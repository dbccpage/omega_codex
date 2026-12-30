import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.AlgebraicDependence

namespace PadicSections.G.UniformizerValuationBounds

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : PadicSections.B.HPlace Ω F)

theorem vc_le (a : Ω) : V.1.valuation (algebraMap Ω F a) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 a)

theorem vc {a : Ω} (ha : a ≠ 0) : V.1.valuation (algebraMap Ω F a) = 1 := by
  refine le_antisymm (vc_le V a) ?_
  have h1 : V.1.valuation (algebraMap Ω F a) * V.1.valuation (algebraMap Ω F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : V.1.ValueGroup) = _ := h1.symm
    _ ≤ V.1.valuation (algebraMap Ω F a) * 1 := mul_le_mul' le_rfl (vc_le V _)
    _ = _ := mul_one _

theorem valuation_aeval_le_one₃ {u : F} (hu : u ∈ V.1) (p : Polynomial Ω) : V.1.valuation (aeval u p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have h1 := (V.1.valuation_le_one_iff u).2 hu
  calc _ ≤ (1 : V.1.ValueGroup) * 1 := mul_le_mul' (vc_le V _) (pow_le_one' h1 _)
    _ = 1 := mul_one _

theorem unif_ne {t : F} (ht : PadicSections.B.IsUnif V t) : t ≠ 0 := by
  intro h0
  exact PadicSections.B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])

theorem uniformizer_notMem_range_algebraMap {t : F} (ht : PadicSections.B.IsUnif V t) : t ∉ Set.range (algebraMap Ω F) := by
  rintro ⟨a, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact unif_ne V ht (map_zero _)
  have := ht.1
  rw [vc V ha] at this
  exact lt_irrefl _ this

theorem exists_valuation_aeval_eq_pow₂ {t : F} (ht : PadicSections.B.IsUnif V t) {p : Polynomial Ω} (hp : p ≠ 0) :
    ∃ m : ℕ, V.1.valuation (aeval t p) = V.1.valuation t ^ m := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨p.rootMultiplicity 0, ?_⟩
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    apply hnd
    rw [dvd_iff_isRoot, IsRoot, ← coeff_zero_eq_eval_zero, h0]
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 ht.1.le
  have hqt : V.1.valuation (aeval t q) = 1 := by
    obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q)
    have e : aeval t q = algebraMap Ω F (q.coeff 0) + t * aeval t r := by
      have := congrArg (aeval t) hr
      rw [map_sub, aeval_C, map_mul, aeval_X] at this
      rw [← this]; ring
    rw [e, Valuation.map_add_eq_of_lt_left, vc V hq0]
    rw [vc V hq0, map_mul]
    calc V.1.valuation t * V.1.valuation (aeval t r) ≤ V.1.valuation t * 1 :=
          mul_le_mul' le_rfl (valuation_aeval_le_one₃ V htV r)
      _ < 1 := by rw [mul_one]; exact ht.1
  conv_lhs => rw [hq]
  rw [map_mul, map_mul, hqt, mul_one, map_pow, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero]

end PadicSections.G.UniformizerValuationBounds
