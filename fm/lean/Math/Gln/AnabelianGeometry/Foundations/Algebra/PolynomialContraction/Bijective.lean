import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Identity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R]

theorem linearMap_apply_C_mul (f : R[X] →ₗ[R] R[X]) (r : R) (x : R[X]) : f (C r * x) = C r * f x := by
  rw [← smul_eq_C_mul, f.map_smul, smul_eq_C_mul]

theorem eq_of_mem_spanXXSq_of_eval_eq {c : R} (hcu : IsUnit c) (hc1 : IsUnit (c - 1)) {x y : R[X]} (hx : x ∈ SpanXXSq R)
    (hy : y ∈ SpanXXSq R) (h1 : eval 1 x = eval 1 y) (hc : eval c x = eval c y) : x = y := by
  have hz : x - y ∈ SpanXXSq R := Submodule.sub_mem _ hx hy
  obtain ⟨r, hr⟩ := exists_eq_C_mul_of_mem_spanXXSq_of_eval_eq_zero hcu hz (by rw [eval_sub, hc, sub_self])
  have h0 : r * (1 - c) = 0 := by
    have := congrArg (eval 1) hr
    rw [eval_sub, h1, sub_self] at this
    simp only [eval_mul, eval_C, eval_X, eval_sub, one_mul] at this
    exact this.symm
  have h1c : IsUnit (1 - c) := by
    have : 1 - c = -(c - 1) := by ring
    rw [this]; exact hc1.neg
  have : r = 0 := h1c.mul_left_eq_zero.1 h0
  rw [this, map_zero, zero_mul] at hr
  exact sub_eq_zero.1 hr

theorem exists_mem_spanXXSq_eval_eq {c : R} (hcu : IsUnit c) (hc1 : IsUnit (c - 1)) (s t : R) :
    ∃ x ∈ SpanXXSq R, eval 1 x = s ∧ eval c x = t := by
  obtain ⟨u, hu⟩ := hcu.mul hc1
  set β := (t - c * s) * ↑u⁻¹ with hβ
  have hβu : β * (c * (c - 1)) = t - c * s := by
    rw [hβ, ← hu, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨C (s - β) * X + C β * X ^ 2, C_mul_X_add_C_mul_X_sq_mem_spanXXSq _ _, ?_, ?_⟩
  · simp
  · simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination hβu

theorem bijOn_spanXXSq_of_eval_eval {c : R} (hcu : IsUnit c) (hc1 : IsUnit (c - 1)) (f : R[X] →ₗ[R] R[X])
    (hm : ∀ x ∈ SpanXXSq R, f x ∈ SpanXXSq R) {l1 lc : R} (hl1 : IsUnit l1) (hlc : IsUnit lc)
    (h1 : ∀ x ∈ SpanXXSq R, eval 1 (f x) = l1 * eval 1 x)
    (hc : ∀ x ∈ SpanXXSq R, eval c (f x) = lc * eval c x) :
    Set.BijOn f (SpanXXSq R) (SpanXXSq R) := by
  refine ⟨fun x hx => hm x hx, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · apply eq_of_mem_spanXXSq_of_eval_eq hcu hc1 hx hy
    · apply hl1.mul_left_cancel; rw [← h1 x hx, ← h1 y hy]; exact congrArg _ hxy
    · apply hlc.mul_left_cancel; rw [← hc x hx, ← hc y hy]; exact congrArg _ hxy
  · obtain ⟨x, hx, hx1, hxc⟩ := exists_mem_spanXXSq_eval_eq hcu hc1 (↑hl1.unit⁻¹ * eval 1 y) (↑hlc.unit⁻¹ * eval c y)
    refine ⟨x, hx, eq_of_mem_spanXXSq_of_eval_eq hcu hc1 (hm x hx) hy ?_ ?_⟩
    · rw [h1 x hx, hx1, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    · rw [hc x hx, hxc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem bijOn_spanXXSq_of_eval_of_eigenvector {w : R} (hw : IsUnit w) (f : R[X] →ₗ[R] R[X])
    (hm : ∀ x ∈ SpanXXSq R, f x ∈ SpanXXSq R) {l mu : R} (hl : IsUnit l) (hmu : IsUnit mu)
    (h : ∀ x ∈ SpanXXSq R, eval w (f x) = l * eval w x)
    (he : f (X * (X - C w)) = C mu * (X * (X - C w))) :
    Set.BijOn f (SpanXXSq R) (SpanXXSq R) := by
  refine ⟨fun x hx => hm x hx, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · have hz : x - y ∈ SpanXXSq R := Submodule.sub_mem _ hx hy
    have hfz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz0 : eval w (x - y) = 0 := by
      have := h _ hz
      rw [hfz, eval_zero] at this
      exact hl.mul_right_eq_zero.1 this.symm
    obtain ⟨r, hr⟩ := exists_eq_C_mul_of_mem_spanXXSq_of_eval_eq_zero hw hz hz0
    rw [hr, linearMap_apply_C_mul, he, ← mul_assoc, ← map_mul] at hfz
    have h2 := congrArg (fun P => P.coeff 2) hfz
    simp only [coeff_two_C_mul_X_mul_X_sub_C, coeff_zero] at h2
    have : r = 0 := hmu.mul_left_eq_zero.1 h2
    rw [this, map_zero, zero_mul] at hr
    exact sub_eq_zero.1 hr
  · set s := ↑hl.unit⁻¹ * eval w y * ↑hw.unit⁻¹ with hs
    have hx0 : C s * X ∈ SpanXXSq R := mem_spanXXSq_iff.2 ⟨s, 0, by simp⟩
    have e1 : l * ↑hl.unit⁻¹ = 1 := hl.mul_val_inv
    have e2 : ↑hw.unit⁻¹ * w = 1 := hw.val_inv_mul
    have hev : eval w (f (C s * X)) = eval w y := by
      rw [h _ hx0, eval_mul, eval_C, eval_X, hs]
      linear_combination (eval w y * (↑hw.unit⁻¹ * w)) * e1 + eval w y * e2
    have hz : y - f (C s * X) ∈ SpanXXSq R := Submodule.sub_mem _ hy (hm _ hx0)
    obtain ⟨r, hr⟩ := exists_eq_C_mul_of_mem_spanXXSq_of_eval_eq_zero hw hz (by rw [eval_sub, hev, sub_self])
    have hu : C (r * ↑hmu.unit⁻¹) * (X * (X - C w)) ∈ SpanXXSq R := by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (X_mul_X_sub_C_mem_spanXXSq w)
    refine ⟨C s * X + C (r * ↑hmu.unit⁻¹) * (X * (X - C w)), Submodule.add_mem _ hx0 hu, ?_⟩
    rw [map_add, linearMap_apply_C_mul f (r * ↑hmu.unit⁻¹) (X * (X - C w)), he, ← mul_assoc, ← map_mul, mul_assoc r, hmu.val_inv_mul, mul_one,
      ← hr, add_sub_cancel]

end Hzk
end G
end PadicSections
