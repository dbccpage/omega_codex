import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.TaylorLift
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.SimpleRootValuation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k K : Type} [Field k] [Field K]

theorem vEvTayU_hom {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (p : A[X]) (q : A) :
    g (p.eval q) = (p.map g).eval (g q) := by
  rw [eval_map, eval₂_hom]

theorem vEvTayU_step {S : Type} [CommRing S] (ι : k →+* S) (x0 y0 : S) (M : Polynomial k[X])
    (a : S[X]) (ha0 : a.coeff 0 = y0) (L : ℕ) (hdiv : X ^ (L + 1) ∣ (vEvTayL_G ι x0 M).eval a)
    (O : ValuationSubring K) (ζ : S →+* ↥O) (X0 ξ η : O) (hξ : ζ x0 + X0 = ξ)
    (hx : O.valuation (X0 : K) < 1) (hy : O.valuation ((ζ y0 - η : O) : K) < 1)
    (hE0 : vEvTayL_E (ζ.comp ι) ξ η M = 0)
    (hE1 : O.valuation ((vEvTayL_E (ζ.comp ι) ξ η (derivative M) : O) : K) = 1) :
    O.valuation (((a.map ζ).eval X0 - η : O) : K) ≤ O.valuation (X0 : K) ^ (L + 1) := by
  have hd : X ^ (L + 1) ∣ (vEvTayL_G (ζ.comp ι) (ζ x0) M).eval (a.map ζ) := by
    have := map_dvd (mapRingHom ζ) hdiv
    rw [map_pow, vEvTayU_hom (mapRingHom ζ), vEvTayL_G_map] at this
    simp only [coe_mapRingHom, map_X] at this
    simpa using this
  have hG : (vEvTayL_G (ζ.comp ι) (ζ x0) M).map (evalRingHom X0) =
      M.map (eval₂RingHom (ζ.comp ι) ξ) := by
    rw [vEvTayL_G_eval, hξ]
  refine vEvTayA_step O _ (a.map ζ) (L + 1) hd X0 η ?_ ?_ ?_
  · rw [hG]; exact hE0
  · rw [hG, derivative_map]; exact hE1
  · obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub X0 0 (a.map ζ)
    have he : (a.map ζ).eval X0 - η = (ζ y0 - η) + X0 * r := by
      rw [sub_zero] at hr
      rw [← coeff_zero_eq_eval_zero, coeff_map, ha0] at hr
      rw [← sub_add_cancel ((a.map ζ).eval X0) (ζ y0), hr]; ring
    rw [he]
    push_cast
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hy ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one r)) hx

end G
end PadicSections

end
