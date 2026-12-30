import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PreservesPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PolynomialEquation

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def frobeniusPullbackEnd {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) :
    Module.End ℤ (B.HDiv κ F) :=
  (AddMonoidHom.mk' (frobeniusPullbackDivisor q fr) (frobeniusPullbackDivisor_add q fr)).toIntLinearMap

theorem frobeniusPullbackEnd_apply {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (E : B.HDiv κ F) : frobeniusPullbackEnd q fr E = frobeniusPullbackDivisor q fr E := rfl

theorem frobeniusPullbackEnd_pow_apply {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (i : ℕ) (E : B.HDiv κ F) (x : B.HPlace κ F) : (frobeniusPullbackEnd q fr ^ i) E x = (q : ℤ) ^ i * E ((⇑fr)^[i] x) := by
  induction i generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, frobeniusPullbackEnd_apply, frobeniusPullbackDivisor_apply, ih, Function.iterate_succ_apply]
    ring

theorem aeval_frobeniusPullbackEnd_apply {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (P : ℤ[X]) (E : B.HDiv κ F) (x : B.HPlace κ F) :
    aeval (frobeniusPullbackEnd q fr) P E x = P.sum fun i a => a * (q : ℤ) ^ i * E ((⇑fr)^[i] x) := by
  rw [aeval_eq_sum_range, Polynomial.sum_over_range]
  · rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Finsupp.smul_apply, frobeniusPullbackEnd_pow_apply, smul_eq_mul, mul_assoc]
  · intro n; simp

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
