import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TrFibA

open Polynomial

variable {R : Type} [CommRing R] {G : R[X]}

def rt (x : AdjoinRoot G →ₐ[R] R) : R := x (AdjoinRoot.root G)

def hq (x : AdjoinRoot G →ₐ[R] R) : R[X] := G /ₘ (X - C (rt x))

def idem (x : AdjoinRoot G →ₐ[R] R) : AdjoinRoot G :=
  algebraMap R (AdjoinRoot G) (Ring.inverse ((hq x).eval (rt x))) *
    aeval (AdjoinRoot.root G) (hq x)

lemma aeval_pt (x : AdjoinRoot G →ₐ[R] R) (q : R[X]) :
    x (aeval (AdjoinRoot.root G) q) = q.eval (rt x) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]; rfl

lemma aeval_self : aeval (AdjoinRoot.root G) G = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

lemma isRoot_of_adjoinRoot_algHom (x : AdjoinRoot G →ₐ[R] R) : G.IsRoot (rt x) := by
  show G.eval (rt x) = 0
  rw [← aeval_pt, aeval_self, map_zero]

lemma factor (x : AdjoinRoot G →ₐ[R] R) : (X - C (rt x)) * hq x = G :=
  mul_divByMonic_eq_iff_isRoot.mpr (isRoot_of_adjoinRoot_algHom x)

lemma hq_eval_rt_eq_derivative_eval (x : AdjoinRoot G →ₐ[R] R) : (hq x).eval (rt x) = (derivative G).eval (rt x) := by
  have h : derivative G = derivative ((X - C (rt x)) * hq x) := by rw [factor]
  rw [h]
  simp [derivative_mul]

lemma isUnit_hq_eval_rt (x : AdjoinRoot G →ₐ[R] R)
    (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) : IsUnit ((hq x).eval (rt x)) := by
  rw [hq_eval_rt_eq_derivative_eval, ← aeval_pt]; exact hu.map x

lemma root_mul (x : AdjoinRoot G →ₐ[R] R) :
    (AdjoinRoot.root G - algebraMap R _ (rt x)) * aeval (AdjoinRoot.root G) (hq x) = 0 := by
  have h := congrArg (aeval (AdjoinRoot.root G)) (factor x)
  rw [map_mul, map_sub, aeval_X, aeval_C, aeval_self] at h
  exact h

lemma aeval_split (x : AdjoinRoot G →ₐ[R] R) (q : R[X]) : ∃ k : AdjoinRoot G,
    aeval (AdjoinRoot.root G) q = algebraMap R _ (q.eval (rt x)) +
      (AdjoinRoot.root G - algebraMap R _ (rt x)) * k := by
  obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := rt x) (p := q)
  refine ⟨aeval (AdjoinRoot.root G) k, ?_⟩
  have h := congrArg (aeval (AdjoinRoot.root G)) hk
  rw [map_sub, map_mul, map_sub, aeval_X, aeval_C, aeval_C] at h
  linear_combination h

lemma mul_idem (x : AdjoinRoot G →ₐ[R] R) (c : AdjoinRoot G) :
    c * idem x = algebraMap R _ (x c) * idem x := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
  rw [← AdjoinRoot.aeval_eq, aeval_pt]
  obtain ⟨k, hk⟩ := aeval_split x q
  rw [hk, idem]
  linear_combination (algebraMap R (AdjoinRoot G) (Ring.inverse ((hq x).eval (rt x))) * k) * root_mul x

lemma pt_idem (x : AdjoinRoot G →ₐ[R] R)
    (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) : x (idem x) = 1 := by
  rw [idem, map_mul, AlgHom.commutes, aeval_pt]
  exact Ring.inverse_mul_cancel _ (isUnit_hq_eval_rt x hu)

lemma idem_sq (x : AdjoinRoot G →ₐ[R] R)
    (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) : idem x * idem x = idem x := by
  rw [mul_idem, pt_idem x hu, map_one, one_mul]

lemma one_sub_idem (x : AdjoinRoot G →ₐ[R] R)
    (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) : ∃ k : AdjoinRoot G,
    1 - idem x = (AdjoinRoot.root G - algebraMap R _ (rt x)) * k := by
  obtain ⟨k, hk⟩ := aeval_split x (hq x)
  set A := algebraMap R (AdjoinRoot G) (Ring.inverse ((hq x).eval (rt x)))
  have hA : A * algebraMap R (AdjoinRoot G) ((hq x).eval (rt x)) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (isUnit_hq_eval_rt x hu), map_one]
  refine ⟨-(A * k), ?_⟩
  rw [idem]
  linear_combination (-A) * hk - hA

lemma pt_idem_other (x y : AdjoinRoot G →ₐ[R] R) (h : IsUnit (rt x - rt y)) :
    x (idem y) = 0 := by
  have h1 := congrArg x (root_mul y)
  rw [map_mul, map_sub, AlgHom.commutes, aeval_pt, map_zero] at h1
  have h2 : (hq y).eval (rt x) = 0 := (h.mul_right_eq_zero).mp h1
  rw [idem, map_mul, AlgHom.commutes, aeval_pt, h2, mul_zero]

lemma idem_mul_other (x y : AdjoinRoot G →ₐ[R] R) (h : IsUnit (rt y - rt x)) :
    idem x * idem y = 0 := by
  rw [mul_idem y, pt_idem_other y x h, map_zero, zero_mul]

lemma hom_ext (x y : AdjoinRoot G →ₐ[R] R) (h : rt x = rt y) : x = y :=
  AdjoinRoot.algHom_ext h

end TrFibA
end G
end PadicSections
