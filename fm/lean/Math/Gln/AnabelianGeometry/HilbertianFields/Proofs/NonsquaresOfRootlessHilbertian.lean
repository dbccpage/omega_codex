import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.HenselMonicQuadratics
set_option autoImplicit false

open Polynomial HilbertianFields.HilbertianProofs.HenselQuadratics

namespace HilbertianFields.HilbertianProofs.NonsquaresOfRootlessHilbertianLemmas
theorem exists_not_isSquare_eval_key {K : Type} [Field K] [CharZero K] (hN : HilbertianFields.RootlessHilbertian K) (q : K[X]) (hq : ∀ x : K[X], x * x ≠ q) :
    ∃ a : K, ¬ IsSquare (q.eval a) := by
  have q0 : q ≠ 0 := fun e => hq 0 (by rw [e, mul_zero])
  have h4 : (4 : K[X]) * q ≠ 0 := mul_ne_zero (by norm_num) q0
  obtain ⟨a, -, ha⟩ := hN {MonicQuadratic 0 (-q)} 1 one_ne_zero (by
    intro f hf
    rw [Finset.mem_singleton.1 hf]
    refine ⟨monicQuadratic_monic _ _, ⟨_, _, _, ?_, monicQuadratic_discriminant_identity _ _⟩, fun x hx => hq x ?_⟩
    · intro e
      first
        | exact h4 (by linear_combination e)
        | exact h4 (by linear_combination -e)
    · simp only [MonicQuadratic, IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
      linear_combination hx)
  refine ⟨a, fun ⟨x, hx⟩ => ha _ (Finset.mem_singleton_self _) x ?_⟩
  simp only [MonicQuadratic, evalEval, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_neg, eval_zero, hx]
  ring
end HilbertianFields.HilbertianProofs.NonsquaresOfRootlessHilbertianLemmas

theorem HilbertianFields.HilbertianProofs.nonsquares_of_rootless_hilbertian : HilbertianFields.NonsquaresOfRootlessHilbertian := by
  intro K _ _ hN
  refine ⟨?_, ?_⟩
  · simpa only [eval_X] using HilbertianFields.HilbertianProofs.NonsquaresOfRootlessHilbertianLemmas.exists_not_isSquare_eval_key hN X fun x hx => by
      have x0 : x ≠ 0 := fun e => X_ne_zero (R := K) (by rw [← hx, e, mul_zero])
      have e := congrArg natDegree hx
      rw [natDegree_mul x0 x0, natDegree_X] at e
      omega
  · refine (HilbertianFields.HilbertianProofs.NonsquaresOfRootlessHilbertianLemmas.exists_not_isSquare_eval_key hN (1 + X ^ 2) fun x hx => ?_).imp fun a ha => by
      have e : eval a (1 + X ^ 2 : K[X]) = 1 + a ^ 2 := by simp
      exact e ▸ ha
    · skip
      have e : (x + X) * (x - X) = 1 := by linear_combination hx
      obtain ⟨u, -, hu⟩ := isUnit_iff.1 (IsUnit.of_mul_eq_one _ e)
      obtain ⟨v, -, hv⟩ := isUnit_iff.1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans e))
      have e2 : (X + X : K[X]) = C (u - v) := by rw [C_sub, hu, hv]; ring
      have e3 := congrArg (fun p => coeff p 1) e2
      simp only [coeff_add, coeff_X_one, coeff_C, one_ne_zero, if_false] at e3
      norm_num at e3
