import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.Basic

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
  {ρ : G →* (R ≃ₐ[ℂ] R)} {x y : R} {F : ℂ[X][X]} {Δ : ℂ[X]}

def qf (h : Prim ρ x y F Δ) (f : R) : ℂ[X][X] := (h.den f).choose

theorem aeval_mul_eq_ev_qf (h : Prim ρ x y F Δ) (f : R) : aeval x Δ * f = ev x y (qf h f) :=
  (h.den f).choose_spec

def ptFun (h : Prim ρ x y F Δ) (u t : ℂ) (f : R) : ℂ := E2 u t (qf h f) / Δ.eval u

theorem ptFun_of (h : Prim ρ x y F Δ) {u t : ℂ} (ht : E2 u t F = 0) (f : R) (q : ℂ[X][X])
    (hq : aeval x Δ * f = ev x y q) : ptFun h u t f = E2 u t q / Δ.eval u := by
  rw [ptFun, E2_congr h ht ((aeval_mul_eq_ev_qf h f).symm.trans hq)]

def pt (h : Prim ρ x y F Δ) (u t : ℂ) (hu : Δ.eval u ≠ 0) (ht : E2 u t F = 0) : R →ₐ[ℂ] ℂ where
  toFun := ptFun h u t
  map_one' := by
    rw [ptFun_of h ht 1 (C Δ) (by rw [mul_one, ev_C]), E2_C, div_self hu]
  map_mul' f g := by
    have e : E2 u t (C Δ * qf h (f * g)) = E2 u t (qf h f * qf h g) := by
      apply E2_congr h ht
      rw [ev_mul, ev_mul, ev_C, ← aeval_mul_eq_ev_qf, ← aeval_mul_eq_ev_qf, ← aeval_mul_eq_ev_qf]
      ring
    rw [map_mul, map_mul, E2_C] at e
    show ptFun h u t (f * g) = ptFun h u t f * ptFun h u t g
    simp only [ptFun]
    rw [div_mul_div_comm, ← e, mul_div_mul_left _ _ hu]
  map_zero' := by
    show ptFun h u t 0 = 0
    rw [ptFun_of h ht 0 0 (by rw [mul_zero, ev_zero]), map_zero, zero_div]
  map_add' f g := by
    show ptFun h u t (f + g) = ptFun h u t f + ptFun h u t g
    rw [ptFun_of h ht (f + g) (qf h f + qf h g) (by rw [ev_add, ← aeval_mul_eq_ev_qf, ← aeval_mul_eq_ev_qf, mul_add]),
      map_add, add_div]
    rfl
  commutes' c := by
    show ptFun h u t (algebraMap ℂ R c) = c
    rw [ptFun_of h ht _ (C (C c * Δ)) (by rw [ev_C, map_mul, aeval_C, mul_comm]), E2_C, eval_mul,
      eval_C, mul_div_assoc, div_self hu, mul_one]

theorem pt_apply (h : Prim ρ x y F Δ) (u t : ℂ) (hu : Δ.eval u ≠ 0) (ht : E2 u t F = 0) (f : R) :
    pt h u t hu ht f = E2 u t (qf h f) / Δ.eval u := rfl

theorem pt_x (h : Prim ρ x y F Δ) (u t : ℂ) (hu : Δ.eval u ≠ 0) (ht : E2 u t F = 0) :
    pt h u t hu ht x = u := by
  show ptFun h u t x = u
  rw [ptFun_of h ht x (C (Δ * X)) (by rw [ev_C, map_mul, aeval_X]), E2_C, eval_mul, eval_X,
    mul_div_cancel_left₀ u hu]

theorem pt_y (h : Prim ρ x y F Δ) (u t : ℂ) (hu : Δ.eval u ≠ 0) (ht : E2 u t F = 0) :
    pt h u t hu ht y = t := by
  show ptFun h u t y = t
  rw [ptFun_of h ht y (C Δ * X) (by rw [ev_mul, ev_C, ev_X]), map_mul, E2_C, E2_X,
    mul_div_cancel_left₀ t hu]

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
