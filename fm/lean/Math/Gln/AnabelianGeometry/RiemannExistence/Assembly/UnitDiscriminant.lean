import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements

noncomputable section

namespace NonPolarizableAndCovers

open Polynomial

theorem exists_derivative_mul_add_mul_eq_one_of_isUnit_discr {R : Type} [CommRing R] (P : R[X]) (hP : P.Monic) (hd : IsUnit P.discr) :
    ∃ p₁ p₂ : R[X], derivative P * p₁ + P * p₂ = 1 := by
  by_cases h0 : P.natDegree = 0
  · have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP h0
    exact ⟨0, 1, by rw [h1]; simp⟩
  · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
      (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl h0)
    have hpos : 0 < P.degree := by
      exact Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
    rw [resultant_deriv hpos, hP.leadingCoeff, mul_one] at hpq
    have hu : IsUnit ((-1 : R) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.discr) :=
      (isUnit_one.neg.pow _).mul hd
    obtain ⟨u, hu'⟩ := hu
    refine ⟨q * C (↑u⁻¹ : R), p * C (↑u⁻¹ : R), ?_⟩
    have e : derivative P * (q * C (↑u⁻¹ : R)) + P * (p * C (↑u⁻¹ : R)) =
        (P * p + derivative P * q) * C (↑u⁻¹ : R) := by ring
    rw [e, hpq, ← hu', ← C_mul, Units.mul_inv, C_1]

def adjoinRootAwayOneEquiv {R : Type} [CommRing R] (P : R[X]) :
    Localization.Away (AdjoinRoot.mk P (1 : R[X])) ≃ₐ[R] AdjoinRoot P :=
  ((IsLocalization.atUnits (AdjoinRoot P) (Submonoid.powers (AdjoinRoot.mk P (1 : R[X])))
    (S := Localization.Away (AdjoinRoot.mk P (1 : R[X])))
    (Submonoid.powers_le.2 ((IsUnit.mem_submonoid_iff (AdjoinRoot.mk P (1 : R[X]))).2
      (by rw [map_one]; exact isUnit_one)))).restrictScalars R).symm

theorem finiteEtale_adjoinRoot_of_isUnit_discr : RiemannExistenceDef2 := by
  intro R _ P hP hd
  obtain ⟨p₁, p₂, h⟩ := exists_derivative_mul_add_mul_eq_one_of_isUnit_discr P hP hd
  let E : StandardEtalePair R := ⟨P, hP, 1, ⟨p₁, p₂, 1, by rw [pow_one]; exact h⟩⟩
  exact ⟨Algebra.Etale.of_equiv (E.equivAwayAdjoinRoot.trans (adjoinRootAwayOneEquiv P)),
    (AdjoinRoot.powerBasis' hP).finite⟩

end NonPolarizableAndCovers

end
