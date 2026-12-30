import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open Polynomial

theorem hasDegreeAtMost_eval_of_degLe_coeff (hW : WeightedDegreeRules) {k L : Type} [Field k] [Field L] {g : ℕ}
    (φ : MvPolynomial (Fin g) k →+* L) (hφ : Function.Injective φ) (x : L) (c0 n d : ℕ)
    (hx : HasDegreeAtMost φ c0 x) (Z : Polynomial (MvPolynomial (Fin g) k)) (hZd : ∀ j, DegLe d (Z.coeff j))
    (hZn : Z.natDegree < n) : HasDegreeAtMost φ (d + n * c0) (Z.eval₂ φ x) := by
  obtain ⟨hadd, hmul, hpoly, hmono, -, -⟩ := hW k L g φ hφ
  have hpow : ∀ j : ℕ, HasDegreeAtMost φ (j * c0) (x ^ j) := by
    intro j
    induction j with
    | zero =>
      have h := (hpoly 0 1).2 (fun i => by rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C])
      rw [map_one] at h
      simpa using h
    | succ j ih =>
      rw [show (j + 1) * c0 = j * c0 + c0 by ring, pow_succ]
      exact hmul _ _ _ _ ih hx
  have hzero : HasDegreeAtMost φ (d + n * c0) 0 := by
    have h := (hpoly (d + n * c0) 0).2 (fun i => by rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _)
    rw [map_zero] at h
    exact h
  rw [eval₂_eq_sum_range]
  refine Finset.sum_induction _ (HasDegreeAtMost φ (d + n * c0)) (fun a b ha hb => hadd _ a b ha hb) hzero ?_
  intro j hj
  have hjn : j ≤ n := by
    have := Finset.mem_range.1 hj
    omega
  refine hmono (d + j * c0) _ _ (by have := Nat.mul_le_mul_right c0 hjn; omega) ?_
  exact hmul _ _ _ _ ((hpoly d _).2 (hZd j)) (hpow j)

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
