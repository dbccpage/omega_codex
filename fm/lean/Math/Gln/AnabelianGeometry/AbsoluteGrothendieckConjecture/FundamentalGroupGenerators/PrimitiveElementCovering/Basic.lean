import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial
noncomputable section

def E2 (u t : ℂ) : ℂ[X][X] →+* ℂ := eval₂RingHom (evalRingHom u) t

theorem E2_apply (u t : ℂ) (q : ℂ[X][X]) : E2 u t q = q.eval₂ (evalRingHom u) t := rfl

theorem E2_eq_eval_map (u t : ℂ) (q : ℂ[X][X]) : E2 u t q = (q.map (evalRingHom u)).eval t := by
  rw [E2_apply, eval_map]

theorem E2_C (u t : ℂ) (c : ℂ[X]) : E2 u t (C c) = c.eval u := by
  simp [E2_apply]

theorem E2_X (u t : ℂ) : E2 u t X = t := by
  simp [E2_apply]

section
variable {R : Type} [CommRing R] [Algebra ℂ R]

def evR (x f : R) : ℂ[X][X] →+* R := eval₂RingHom (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom f

theorem ev_eq (x f : R) (q : ℂ[X][X]) : ev x f q = evR x f q := rfl

theorem ev_C (x f : R) (c : ℂ[X]) : ev x f (C c) = aeval x c := by
  simp [ev]

theorem ev_X (x f : R) : ev x f X = f := by
  simp [ev]

theorem ev_zero (x f : R) : ev x f 0 = 0 := by
  rw [ev_eq, map_zero]

theorem ev_mul (x f : R) (p q : ℂ[X][X]) : ev x f (p * q) = ev x f p * ev x f q := by
  rw [ev_eq, ev_eq, ev_eq, map_mul]

theorem ev_add (x f : R) (p q : ℂ[X][X]) : ev x f (p + q) = ev x f p + ev x f q := by
  rw [ev_eq, ev_eq, ev_eq, map_add]

theorem ev_sub (x f : R) (p q : ℂ[X][X]) : ev x f (p - q) = ev x f p - ev x f q := by
  rw [ev_eq, ev_eq, ev_eq, map_sub]

theorem comp_aeval (P : R →ₐ[ℂ] ℂ) (x : R) :
    (P : R →+* ℂ).comp (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom = evalRingHom (P x) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp

theorem pt_aeval (P : R →ₐ[ℂ] ℂ) (x : R) (c : ℂ[X]) : P (aeval x c) = c.eval (P x) := by
  have := congrArg (fun φ : ℂ[X] →+* ℂ => φ c) (comp_aeval P x)
  simpa using this

theorem pt_ev (P : R →ₐ[ℂ] ℂ) (x f : R) (q : ℂ[X][X]) : P (ev x f q) = E2 (P x) (P f) q := by
  show (P : R →+* ℂ) (q.eval₂ (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom f) = _
  rw [hom_eval₂, comp_aeval, E2_apply]
  rfl

variable {G : Type} [Group G] [Fintype G] {ρ : G →* (R ≃ₐ[ℂ] R)} {x y : R} {F : ℂ[X][X]} {Δ : ℂ[X]}

theorem den_unique (h : Prim ρ x y F Δ) (P Q : R →ₐ[ℂ] ℂ) (hx : P x = Q x) (hy : P y = Q y)
    (hΔ : Δ.eval (P x) ≠ 0) : P = Q := by
  ext f
  obtain ⟨q, hq⟩ := h.den f
  have h1 := congrArg P hq
  have h2 := congrArg Q hq
  rw [map_mul, pt_ev, pt_aeval] at h1 h2
  rw [hx, hy] at h1
  rw [hx] at hΔ
  exact mul_left_cancel₀ hΔ (h1.trans h2.symm)

theorem E2_of_ker (h : Prim ρ x y F Δ) {u t : ℂ} (ht : E2 u t F = 0) {q : ℂ[X][X]}
    (hq : ev x y q = 0) : E2 u t q = 0 := by
  obtain ⟨r, rfl⟩ := h.ker q hq
  rw [map_mul, ht, zero_mul]

theorem E2_congr (h : Prim ρ x y F Δ) {u t : ℂ} (ht : E2 u t F = 0) {q q' : ℂ[X][X]}
    (hq : ev x y q = ev x y q') : E2 u t q = E2 u t q' := by
  have := E2_of_ker h ht (q := q - q') (by rw [ev_sub, hq, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem ev_F (h : Prim ρ x y F Δ) : ev x y F = 0 := by
  rw [ev, ← eval_map, h.prod, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)

theorem E2_F (h : Prim ρ x y F Δ) (P : R →ₐ[ℂ] ℂ) : E2 (P x) (P y) F = 0 := by
  rw [← pt_ev, ev_F h, map_zero]

end
end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
