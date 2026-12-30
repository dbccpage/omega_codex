import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.DoubleCoverPoint
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ReflectedPolynomial

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem ne_zero_of_transcendental₂ {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F}
    (htr : Transcendental K x) : x ≠ 0 := by
  intro h0
  exact X_ne_zero ((transcendental_iff).1 htr X (by simp [h0]))

theorem div_pow_sq_eq_aeval_inv_reflect {K F : Type*} [Field K] [Field F] [Algebra K F] {x y : F} {f : K[X]}
    (hx : x ≠ 0) (hy : y ^ 2 = aeval x f) {g : ℕ} (hN : f.natDegree ≤ 2 * g + 2) :
    (y / x ^ (g + 1)) ^ 2 = aeval x⁻¹ (reflect (2 * g + 2) f) := by
  have e := aeval_inv_mul_pow_eq_aeval_reflect (K := K) hx (p := reflect (2 * g + 2) f)
    (natDegree_reflect_le.trans (max_le le_rfl hN))
  rw [reflect_reflect, ← hy] at e
  rw [div_pow, ← e, ← pow_mul, show (g + 1) * 2 = 2 * g + 2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]

theorem one_y_independent_at_infinity {K F : Type*} [Field K] [Field F] [Algebra K F] {x y : F} (hx : x ≠ 0)
    (g : ℕ) (hind : ∀ p q : K[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) :
    ∀ p q : K[X], aeval x⁻¹ p + aeval x⁻¹ q * (y / x ^ (g + 1)) = 0 → p = 0 ∧ q = 0 := by
  intro p q h
  set M := p.natDegree + q.natDegree + (g + 1)
  have hp : p.natDegree ≤ M := by omega
  have hq : (q * X ^ (g + 1)).natDegree ≤ M :=
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := K) (g + 1); omega)
  have key : aeval x (reflect M p) + aeval x (reflect M (q * X ^ (g + 1))) * y = 0 := by
    rw [← aeval_inv_mul_pow_eq_aeval_reflect hx hp, ← aeval_inv_mul_pow_eq_aeval_reflect hx hq]
    simp only [map_mul, map_pow, aeval_X]
    linear_combination x ^ M * h
  obtain ⟨h1, h2⟩ := hind _ _ key
  rw [reflect_eq_zero_iff] at h1 h2
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ X_ne_zero)⟩

theorem curvePointHasPlace_holds : CurvePointHasPlace.{u} := by
  intro K F _ _ _ _ f g C hS
  obtain ⟨hg, -, hsq, hdeg⟩ := hS
  have hd : f.degree ≠ 0 := fun h0 => by
    rw [degree_eq_natDegree hsq.ne_zero] at h0
    have : f.natDegree = 0 := by exact_mod_cast h0
    omega
  have hN : f.natDegree ≤ 2 * g + 2 := by omega
  have hind := one_y_independent_of_squarefree C.eq C.tr hsq hd
  have hx := ne_zero_of_transcendental₂ C.tr
  refine ⟨fun a b hab => exists_place_at_double_cover_point C.eq hind a b hab, fun w hw => ?_⟩
  have h0 : w ^ 2 = (reflect (2 * g + 2) f).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, hw]
  exact exists_place_at_double_cover_point (div_pow_sq_eq_aeval_inv_reflect hx C.eq hN) (one_y_independent_at_infinity hx g hind) 0 w h0

end K
end PadicSections

end
