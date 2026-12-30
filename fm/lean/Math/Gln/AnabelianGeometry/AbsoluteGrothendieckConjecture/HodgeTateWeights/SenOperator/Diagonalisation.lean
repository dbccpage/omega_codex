import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Mathlib.LinearAlgebra.Lagrange

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open Polynomial Matrix

noncomputable section

theorem vecMul_finset_sum {K : Type} [CommRing K] {R : ℕ} (f : Fin R → K) {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin R) (Fin R) K) : f ᵥ* (∑ j ∈ s, A j) = ∑ j ∈ s, f ᵥ* A j :=
  map_sum (AddMonoidHom.mk' (fun B : Matrix (Fin R) (Fin R) K => f ᵥ* B) (fun a b => Matrix.vecMul_add a b f)) A s

theorem exists_eigenvector_sum_of_aeval_eq_zero {K : Type} [Field K] [CharZero K] {R : ℕ} (N : Matrix (Fin R) (Fin R) K) (J : ℕ)
    (hN : aeval N (IntegerWeightPolynomial K J) = 0) (f : Fin R → K) :
    ∃ e : ℕ → Fin R → K, (∀ j ∈ Finset.range J, ∀ t, ∑ i, e j i * N i t = (1 - (j : K)) * e j t) ∧
      f = ∑ j ∈ Finset.range J, e j := by
  classical
  set s := Finset.range J
  let v : ℕ → K := fun j => 1 - (j : K)
  have hv : Set.InjOn v s := fun a _ b _ hab => by
    have : (a : K) = b := by simpa [v] using hab
    exact_mod_cast this
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨fun _ => 0, fun j hj => by simp [hs] at hj, ?_⟩
    have h1 : aeval N (IntegerWeightPolynomial K J) = 1 := by
      rw [IntegerWeightPolynomial]
      change aeval N (∏ j ∈ s, (X - C (1 - (j : K)))) = 1
      rw [hs, Finset.prod_empty, map_one]
    rw [hN] at h1
    rw [hs, Finset.sum_empty]
    funext i
    have := congrArg (fun B => (f ᵥ* B) i) h1
    simpa using this.symm
  refine ⟨fun j => f ᵥ* aeval N (Lagrange.basis s v j), fun j hj t => ?_, ?_⟩
  · have hQ : Lagrange.basis s v j * (X - C (v j)) =
        C (∏ i ∈ s.erase j, (v j - v i)⁻¹) * IntegerWeightPolynomial K J := by
      rw [Lagrange.basis]
      simp only [Lagrange.basisDivisor]
      rw [Finset.prod_mul_distrib, mul_assoc, Finset.prod_erase_mul _ _ hj, map_prod]
      rfl
    have h0 := congrArg (aeval N) hQ
    rw [map_mul, map_mul, hN, mul_zero, map_sub, aeval_X, aeval_C, Matrix.mul_sub, sub_eq_zero] at h0
    have h2 := congrArg (fun B => (f ᵥ* B) t) h0
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one] at h2
    show (f ᵥ* aeval N (Lagrange.basis s v j) ᵥ* N) t = _
    rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_smul]
    rfl
  · rw [← vecMul_finset_sum, ← map_sum, Lagrange.sum_basis hv hs, map_one, Matrix.vecMul_one]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
