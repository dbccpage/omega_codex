import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.HenselLifting

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k : Type} [Field k]

def vEvTayL_G {S : Type} [CommRing S] (ι : k →+* S) (x0 : S) (M : Polynomial k[X]) :
    Polynomial S[X] :=
  M.map (eval₂RingHom (C.comp ι) (C x0 + X))

def vEvTayL_E {S : Type} [CommRing S] (ι : k →+* S) (x0 y0 : S) (M : Polynomial k[X]) : S :=
  (M.map (eval₂RingHom ι x0)).eval y0

theorem eval_eval_eq_eval_map_evalRingHom {S : Type} [CommRing S] (p : Polynomial S[X]) (q : S[X]) (r : S) :
    (p.eval q).eval r = (p.map (evalRingHom r)).eval (q.eval r) := by
  rw [eval_map, ← coe_evalRingHom, Polynomial.eval, hom_eval₂]
  rfl

theorem vEvTayL_G_eval {S : Type} [CommRing S] (ι : k →+* S) (x0 r : S) (M : Polynomial k[X]) :
    (vEvTayL_G ι x0 M).map (evalRingHom r) = M.map (eval₂RingHom ι (x0 + r)) := by
  unfold vEvTayL_G
  rw [Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp

theorem vEvTayL_G_map {S T : Type} [CommRing S] [CommRing T] (ι : k →+* S) (x0 : S)
    (M : Polynomial k[X]) (ζ : S →+* T) :
    (vEvTayL_G ι x0 M).map (mapRingHom ζ) = vEvTayL_G (ζ.comp ι) (ζ x0) M := by
  unfold vEvTayL_G
  rw [Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp

theorem vEvTayL_E_map {S T : Type} [CommRing S] [CommRing T] (ι : k →+* S) (x0 y0 : S)
    (M : Polynomial k[X]) (ζ : S →+* T) :
    ζ (vEvTayL_E ι x0 y0 M) = vEvTayL_E (ζ.comp ι) (ζ x0) (ζ y0) M := by
  unfold vEvTayL_E
  rw [← eval₂_hom, ← eval_map, Polynomial.map_map]
  congr 2
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp
  · simp

theorem vEvTayL_lift {S : Type} [CommRing S] (ι : k →+* S) (x0 y0 c : S) (M : Polynomial k[X])
    (h0 : vEvTayL_E ι x0 y0 M = 0) (h1 : vEvTayL_E ι x0 y0 (derivative M) * c = 1) (L : ℕ) :
    ∃ a : S[X], a.coeff 0 = y0 ∧ X ^ (L + 1) ∣ (vEvTayL_G ι x0 M).eval a := by
  have hX : ∀ p : S[X], p ∈ Ideal.span {(X : S[X])} ↔ p.eval 0 = 0 := by
    intro p
    rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
  have hQ0 : ((vEvTayL_G ι x0 M).eval (C y0)).eval 0 = vEvTayL_E ι x0 y0 M := by
    rw [eval_eval_eq_eval_map_evalRingHom, vEvTayL_G_eval, add_zero, eval_C]; rfl
  have hQ1 : ((vEvTayL_G ι x0 M).derivative.eval (C y0)).eval 0 =
      vEvTayL_E ι x0 y0 (derivative M) := by
    have : (vEvTayL_G ι x0 M).derivative = vEvTayL_G ι x0 (derivative M) := by
      unfold vEvTayL_G; rw [derivative_map]
    rw [this, eval_eval_eq_eval_map_evalRingHom, vEvTayL_G_eval, add_zero, eval_C]; rfl
  obtain ⟨a, ha, hQa⟩ := exists_hensel_lift_mod_ideal_pow (Ideal.span {(X : S[X])}) (vEvTayL_G ι x0 M) (C y0) (C c)
    ((hX _).2 (by rw [hQ0, h0]))
    ((hX _).2 (by rw [eval_sub, eval_mul, hQ1, eval_one, eval_C, h1, sub_self])) L
  refine ⟨a, ?_, ?_⟩
  · have := (hX _).1 ha
    rw [eval_sub, eval_C, ← coeff_zero_eq_eval_zero, sub_eq_zero] at this
    exact this
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hQa
    exact hQa

end G
end PadicSections

end
