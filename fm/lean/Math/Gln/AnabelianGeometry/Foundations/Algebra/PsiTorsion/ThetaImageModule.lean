import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.Defs
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.ThetaLinear

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaIterateLinear

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic

variable {X : FrobeniusLevelData}

theorem Th_iter_mul (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : ℕ) (b z : X.A) :
    b * (X.ThetaOperator₂ n0 x0 0)^[N] z = (X.ThetaOperator₂ n0 x0 0)^[N] (X.Dt.si^[n0 * N] b * z) := by
  induction N generalizing b z with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ← theta_frobenius_iterate_mul, ih, Function.iterate_succ_apply']
    congr 2
    rw [← Function.iterate_add_apply, show n0 * N + n0 = n0 * (N + 1) by ring]

theorem R0_y_mul {La : Finset X.A} {r : X.A} (hr : r ∈ R0 X La) : X.Dt.y * r ∈ R0 X La := by
  refine Submodule.span_induction (p := fun r _ => X.Dt.y * r ∈ R0 X La) ?_ ?_ ?_ ?_ hr
  · rintro z ⟨j, l, hl, rfl⟩
    exact Submodule.subset_span ⟨j + 1, l, hl, by ring⟩
  · simp
  · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
  · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem gen_mem (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
    (N j : ℕ) {l : X.A} (hl : l ∈ La) :
    (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * X.Dt.y ^ j * l) ∈ ThetaIterateSpan X n0 x0 D La :=
  Submodule.subset_span ⟨N, j, l, hl, rfl⟩

theorem theta_zero_iterate_eq_linear_pow (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (N : ℕ) (a : X.A) :
    (X.ThetaOperator₂ n0 x0 0)^[N] a = ((ThL hX n0 x0 0) ^ N) a := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]; rfl

theorem R0_mem (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
    (N : ℕ) {r : X.A} (hr : r ∈ R0 X La) :
    (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * r) ∈ ThetaIterateSpan X n0 x0 D La := by
  refine Submodule.span_induction
    (p := fun r _ => (X.ThetaOperator₂ n0 x0 0)^[N] (X.EvalAtCoordinate D * r) ∈ ThetaIterateSpan X n0 x0 D La) ?_ ?_ ?_ ?_ hr
  · rintro z ⟨j, l, hl, rfl⟩
    rw [← mul_assoc]; exact gen_mem n0 x0 D N j hl
  · rw [mul_zero, theta_zero_iterate_eq_linear_pow hX, map_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [mul_add, theta_zero_iterate_eq_linear_pow hX, map_add, ← theta_zero_iterate_eq_linear_pow hX, ← theta_zero_iterate_eq_linear_pow hX]
    exact add_mem ha hb
  · intro c a _ ha; rw [mul_smul_comm, theta_zero_iterate_eq_linear_pow hX, map_smul, ← theta_zero_iterate_eq_linear_pow hX]
    exact Submodule.smul_mem _ c ha

end ThetaIterateLinear
end Hzk
end G
end PadicSections
