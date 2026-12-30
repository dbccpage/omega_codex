import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots Polynomial

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem weil_local_component_eq_mul_derivative_eval (hF : B.IsFunField k L) {g0 : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g0 K0 om) (S : Finset (B.HPlace k L)) (t s h : L) (c : k) (P : k[X]) (n : ℕ)
    (hP : P = ∏ x ∈ S, (X - C (vl x s))) (hn : P.natDegree ≤ n) (hn0 : 0 < n)
    (hinj : Set.InjOn (fun x => vl x s) (S : Set (B.HPlace k L)))
    (hloc : ∀ x ∈ S, K0 x = 0 ∧ B.IsUnif x (t - algebraMap k L c) ∧ s ∈ x.1 ∧ h ∈ x.1)
    (x0 : B.HPlace k L) (hx0 : x0 ∈ S) :
    ∑ i ∈ Finset.range n, (P /ₘ (X - C (vl x0 s))).coeff i *
        ∑ x ∈ S, om (Pi.single x (h * s ^ i / (t - algebraMap k L c))) =
      vl x0 h * om (Pi.single x0 (t - algebraMap k L c)⁻¹) * P.derivative.eval (vl x0 s) := by
  set Q := P /ₘ (X - C (vl x0 s)) with hQ
  have hroot : ∀ x ∈ S, P.IsRoot (vl x s) := by
    intro x hx
    rw [hP, IsRoot, eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have hPQ : (X - C (vl x0 s)) * Q = P := (mul_divByMonic_eq_iff_isRoot).2 (hroot x0 hx0)
  have hQdeg : Q.natDegree < n := by
    rw [hQ, natDegree_divByMonic P (monic_X_sub_C _), natDegree_X_sub_C]; omega
  have hterm : ∀ x ∈ S, ∀ i, om (Pi.single x (h * s ^ i / (t - algebraMap k L c))) =
      vl x h * vl x s ^ i * om (Pi.single x (t - algebraMap k L c)⁻¹) := by
    intro x hx i
    obtain ⟨hK, hu, hs, hh⟩ := hloc x hx
    rw [weilDifferential_single_div_uniformizer hF hW x _ _ hK hu (x.1.mul_mem _ _ hh (x.1.pow_mem hs i)),
      vl_mul_of_isFunField hF x _ _ hh (x.1.pow_mem hs i), vl_pow₂ hF x s hs i]
  have hswap : ∑ i ∈ Finset.range n, Q.coeff i * ∑ x ∈ S, om (Pi.single x (h * s ^ i / (t - algebraMap k L c))) =
      ∑ x ∈ S, vl x h * om (Pi.single x (t - algebraMap k L c)⁻¹) * Q.eval (vl x s) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [eval_eq_sum_range' hQdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm x hx i]; ring
  rw [hswap, Finset.sum_eq_single x0]
  · congr 1
    rw [← hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  · intro x hx hne
    have h0 : (vl x s - vl x0 s) * Q.eval (vl x s) = 0 := by
      have := hroot x hx
      rw [IsRoot, ← hPQ, eval_mul, eval_sub, eval_X, eval_C] at this
      exact this
    have hne' : vl x s - vl x0 s ≠ 0 := sub_ne_zero.2 fun he => hne (hinj hx hx0 he)
    rw [(mul_eq_zero.1 h0).resolve_left hne', mul_zero]
  · intro h; exact absurd hx0 h

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
