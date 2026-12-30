import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.SeparabilityBezoutIdentityLemmas
open Polynomial
variable {R F : Type} [CommRing R] [Field F] (ι : R →+* F) (h : R[X])

theorem separable_map_of_bezout₂ (inj : Function.Injective ι) {a b : R[X]} {d : R} (d0 : d ≠ 0) (e : a * h + b * derivative h = C d) :
    (h.map ι).Separable := by
  have e' := congrArg (Polynomial.map ι) e
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at e'
  refine ⟨C (ι d)⁻¹ * a.map ι, C (ι d)⁻¹ * b.map ι, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, e', ← C_mul, inv_mul_cancel₀ ((map_ne_zero_iff ι inj).2 d0), C_1]

theorem exists_bezout_of_separable_map (inj : Function.Injective ι) (s : (h.map ι).Separable) :
    ∃ (a b : R[X]) (d : R), d ≠ 0 ∧ a * h + b * derivative h = C d := by
  have := inj.isDomain ι
  let K := FractionRing R
  have e : h.map ι = (h.map (algebraMap R K)).map (IsFractionRing.lift inj) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  rw [e, separable_map] at s
  obtain ⟨a, b, s⟩ := s
  obtain ⟨c, c0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨d, d0, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨C d * IsLocalization.integerNormalization (nonZeroDivisors R) a, C c * IsLocalization.integerNormalization (nonZeroDivisors R) b,
    c * d, mul_ne_zero (nonZeroDivisors.ne_zero c0) (nonZeroDivisors.ne_zero d0),
    Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hc, hd, ← derivative_map, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  linear_combination C (algebraMap R K c) * C (algebraMap R K d) * s

end HilbertianFields.HilbertianProofs.SeparabilityBezoutIdentityLemmas
