import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.Commutator
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}

theorem mul_transpose_eq_zero_of_idempotent (P L : Matrix (Fin R) (Fin R) K) (hPP : P * P = P) (h : P * L + L * Pᵀ = 0) :
    L * Pᵀ = 0 := by
  have hQQ : Pᵀ * Pᵀ = Pᵀ := by rw [← Matrix.transpose_mul, hPP]
  have h1 : P * L = -(L * Pᵀ) := eq_neg_of_add_eq_zero_left h
  have h2 : P * L = L * Pᵀ := by
    calc P * L = P * (P * L) := by rw [← Matrix.mul_assoc, hPP]
      _ = -((P * L) * Pᵀ) := by rw [h1, Matrix.mul_neg, ← Matrix.mul_assoc, h1]
      _ = L * Pᵀ := by rw [h1, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hQQ]
  have h3 : L * Pᵀ = -(L * Pᵀ) := h2.symm.trans h1
  ext i j
  have h4 := congrFun (congrFun h3 i) j
  simp only [Matrix.neg_apply] at h4
  have h5 : (2 : K) * (L * Pᵀ) i j = 0 := by linear_combination h4
  simpa using h5

theorem matrices_eq_zero_of_tensor_commutator_sum {m : ℕ} (P : Matrix (Fin R) (Fin R) K) (hPP : P * P = P)
    (L : Fin (m + 1) → Matrix (Fin R) (Fin R) K) (v : Fin (m + 1) → Fin R → K)
    (hL : ∀ c, P * L c + L c * Pᵀ = 0) (hv : ∀ c, P.mulVec (v c) = v c) (hlast : L (Fin.last m) = 0)
    (hind : LinearIndependent K (fun c : Fin m => v c.castSucc))
    (hS : ∀ i j k, ∑ c, (L c i j * v c k - v c i * L c j k) = 0) : ∀ c, L c = 0 := by
  have h1 : ∀ i j k, ∑ c, L c i j * v c k = 0 := by
    intro i j k
    have e : ∑ k', P k k' * ∑ c, (L c i j * v c k' - v c i * L c j k') = ∑ c, L c i j * v c k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have a1 : ∑ k', P k k' * v c k' = v c k := congrFun (hv c) k
      have a2 : ∑ k', L c j k' * P k k' = 0 := by
        have := congrFun (congrFun (mul_transpose_eq_zero_of_idempotent P (L c) hPP (hL c)) j) k
        simpa [Matrix.mul_apply] using this
      calc ∑ k', P k k' * (L c i j * v c k' - v c i * L c j k')
          = L c i j * ∑ k', P k k' * v c k' - v c i * ∑ k', L c j k' * P k k' := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k' _ => by ring
        _ = L c i j * v c k := by rw [a1, a2]; ring
    rw [← e]
    simp [hS]
  have h2 : ∀ (c : Fin m) i j, L c.castSucc i j = 0 := by
    intro c i j
    refine Fintype.linearIndependent_iff.1 hind (fun c => L c.castSucc i j) ?_ c
    funext k
    have := h1 i j k
    rw [Fin.sum_univ_castSucc, hlast] at this
    simpa [Finset.sum_apply] using this
  intro c
  refine Fin.lastCases hlast (fun c => ?_) c
  ext i j
  exact h2 c i j

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
