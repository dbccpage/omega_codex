import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.LinearEndomorphism

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem mapDomain_frobeniusPullbackDivisor {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra κ F]
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (fr' : B.HPlace k L ≃ B.HPlace k L)
    (rp : B.HPlace κ F → B.HPlace k L) (hc : ∀ x, rp (fr x) = fr' (rp x)) (E : B.HDiv κ F) :
    Finsupp.mapDomain rp (frobeniusPullbackDivisor q fr E) = frobeniusPullbackDivisor q fr' (Finsupp.mapDomain rp E) := by
  have h1 : rp ∘ fr.symm = fr'.symm ∘ rp := by
    funext x; simp only [Function.comp_apply]
    rw [Equiv.eq_symm_apply, ← hc, Equiv.apply_symm_apply]
  simp only [frobeniusPullbackDivisor, Finsupp.mapDomain_smul, Finsupp.equivMapDomain_eq_mapDomain]
  rw [← Finsupp.mapDomain_comp, h1, Finsupp.mapDomain_comp]

theorem mapDomain_frobeniusPullbackEnd_pow {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra κ F]
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (fr' : B.HPlace k L ≃ B.HPlace k L)
    (rp : B.HPlace κ F → B.HPlace k L) (hc : ∀ x, rp (fr x) = fr' (rp x)) (i : ℕ) (E : B.HDiv κ F) :
    Finsupp.mapDomain rp ((frobeniusPullbackEnd q fr ^ i) E) = (frobeniusPullbackEnd q fr' ^ i) (Finsupp.mapDomain rp E) := by
  induction i generalizing E with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, frobeniusPullbackEnd_apply q fr,
      mapDomain_frobeniusPullbackDivisor q fr fr' rp hc, frobeniusPullbackEnd_apply q fr']

theorem mapDomain_aeval_frobeniusPullbackEnd {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra κ F]
    (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F) (fr' : B.HPlace k L ≃ B.HPlace k L)
    (rp : B.HPlace κ F → B.HPlace k L) (hc : ∀ x, rp (fr x) = fr' (rp x)) (P : ℤ[X]) (E : B.HDiv κ F) :
    Finsupp.mapDomain rp (aeval (frobeniusPullbackEnd q fr) P E) = aeval (frobeniusPullbackEnd q fr') P (Finsupp.mapDomain rp E) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.mapDomain_smul, mapDomain_frobeniusPullbackEnd_pow q fr fr' rp hc]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
