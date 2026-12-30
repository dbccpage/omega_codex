import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.PsiOnLaurentMonomials
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.ExpandPowerDivisible
import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.TorsionSubmodule

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusIterateAeval

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule PsiOnPowers PsiIterateUnitTerm

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem Dy_eq_aeval (P : Polynomial X.Wk) : X.EvalAtCoordinate P = aeval X.Dt.y P := by
  unfold FrobeniusLevelData.EvalAtCoordinate; rw [aeval_def, eval_map]

theorem aeval_y_mul_mem_Om (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
    {S : X.A} (hC : IsIntegralLiftChoice X La S) (P : Polynomial X.Wk) {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) :
    aeval X.Dt.y P * a ∈ ThetaIterateSpan X n0 x0 D La := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mul]; exact add_mem hf hg
  | monomial n c =>
    rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (y_pow_mul_mem_Om hX n0 x0 D hC n ha)

theorem frobenius_iterate_map_add (n : ℕ) (a b : X.A) : X.Dt.si^[n] (a + b) = X.Dt.si^[n] a + X.Dt.si^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem frobenius_iterate_map_pow (n : ℕ) (a : X.A) (k : ℕ) : X.Dt.si^[n] (a ^ k) = (X.Dt.si^[n] a) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_one]
  | succ k ih => rw [pow_succ, frobenius_iterate_map_mul, ih, pow_succ]

theorem frobenius_iterate_aeval_eq_aeval_expand (hX : X.IsFrobeniusLevelData) (n : ℕ) (P : Polynomial X.Wk) :
    X.Dt.si^[n] (aeval X.Dt.y P) = aeval X.Dt.y (expand X.Wk (X.q ^ n) P) := by
  rw [expand_aeval, ← frobenius_iterate_eq_pow_pow n _ (PAdicIdealPowers.si_y_eq_y_pow_q hX)]
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, frobenius_iterate_map_add, hf, hg]
  | monomial k c => rw [aeval_monomial, aeval_monomial, frobenius_iterate_map_mul, frobenius_iterate_algebraMap hX, frobenius_iterate_map_pow]

end FrobeniusIterateAeval
end Hzk
end G
end PadicSections
