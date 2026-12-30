import Mathlib
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOperators
open ArtinAllFields.EF.BlockStep₂
variable {A C 𝔄 ι κ : Type*} [CommRing A] [CommRing C] [Ring 𝔄] [Algebra C 𝔄] (f : A →+* C)

def listPolynomialMul (P Q : List ι →₀ A) : List ι →₀ A := P.sum fun w a => Q.sum fun u b => Finsupp.single (w ++ u) (a * b)

def substP (P : List ι →₀ A) (Q : Polynomial A) : List ι →₀ A := Q.sum fun i c => c • ((listPolynomialMul P)^[i] (Finsupp.single [] 1))

theorem wordEval_mapDomain (v : κ → 𝔄) (o : ι → κ) (P : List ι →₀ A) : evalWords f v (Finsupp.mapDomain (List.map o) P) = evalWords f (v ∘ o) P := by
  unfold evalWords
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_smul, List.map_map]

theorem listPolynomialEval_single_nil_one (v : ι → 𝔄) : evalWords f v (Finsupp.single [] 1) = 1 := by simp [evalWords]

theorem evalListPolynomial_smul (v : ι → 𝔄) (a : A) (P : List ι →₀ A) : evalWords f v (a • P) = f a • evalWords f v P := by
  unfold evalWords
  rw [Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
  simp [mul_smul]

theorem wordEval_mul (v : ι → 𝔄) (P Q : List ι →₀ A) : evalWords f v (listPolynomialMul P Q) = evalWords f v P * evalWords f v Q := by
  classical
  unfold evalWords listPolynomialMul
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_smul]), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [Finsupp.sum_single_index (by simp), List.map_append, List.prod_append, map_mul, smul_mul_smul_comm]

theorem wordEval_subst_eq_aeval (v : ι → 𝔄) (P : List ι →₀ A) (Q : Polynomial A) : evalWords f v (substP P Q) = Polynomial.aeval (evalWords f v P) (Q.map f) := by
  have it : ∀ i, evalWords f v ((listPolynomialMul P)^[i] (Finsupp.single [] 1)) = evalWords f v P ^ i := fun i => by
    induction i with
    | zero => simp [listPolynomialEval_single_nil_one]
    | succ i ih => rw [Function.iterate_succ_apply', wordEval_mul, ih, pow_succ']
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  unfold substP
  rw [Polynomial.sum_def]
  let φ : (List ι →₀ A) →+ 𝔄 := AddMonoidHom.mk' (evalWords f v) fun P Q => Finsupp.sum_add_index' (by simp) (by simp [add_smul])
  rw [show evalWords f v _ = φ _ from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show φ _ = evalWords f v _ from rfl, evalListPolynomial_smul, it, Algebra.smul_def]
  rfl

theorem residue_wordEval_subst_eq_pow_of_map_eq_X_pow {k : Type*} [Field k] [Algebra k 𝔄] (g : A →+* k) (v : ι → 𝔄) (P : List ι →₀ A) {Q : Polynomial A} {d : ℕ}
    (h : Q.map g = Polynomial.X ^ d) : evalWords g v (substP P Q) = evalWords g v P ^ d := by
  rw [wordEval_subst_eq_aeval, h, map_pow, Polynomial.aeval_X]

end ArtinAllFieldsProofs.DiscComplexOperators
end
