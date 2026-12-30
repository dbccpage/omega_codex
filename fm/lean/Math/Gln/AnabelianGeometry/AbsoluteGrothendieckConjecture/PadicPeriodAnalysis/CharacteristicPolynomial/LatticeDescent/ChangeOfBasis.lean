import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.SubspaceIndependence

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {n m : ℕ}

theorem sum_smul_sum_matrix_smul (c : Fin m → F) (M : Matrix (Fin m) (Fin m) F) (b : Fin m → (Fin n → F)) :
    ∑ k, c k • ∑ i, M i k • b i = ∑ i, (∑ k, M i k * c k) • b i := by
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

theorem exists_integral_matrix_changeOfBasis (δ : F →+ F) (hδ1 : ∀ f : F, ‖f‖ ≤ 1 → ‖δ f‖ ≤ 1)
    (Ut : (Fin n → F) →+ (Fin n → F)) (V : Submodule F (Fin n → F))
    (hUl : ∀ (f : F) v, v ∈ V → Ut (f • v) = δ f • v + f • Ut v)
    (b : Fin m → (Fin n → F)) (hbV : ∀ i, b i ∈ V) (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F))
    (hU : ∀ j, Ut (b j) = ∑ i, (A i j : F) • b i)
    (P Q : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F)) (hPQ : P * Q = 1) :
    ∃ A' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F), ∀ j,
      Ut (∑ i, (P i j : F) • b i) = ∑ k, (A' k j : F) • ∑ i, (P i k : F) • b i := by
  let dP : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F) := fun i j => ⟨δ (P i j), hδ1 _ (P i j).2⟩
  refine ⟨Q * (dP + A * P), fun j => ?_⟩
  have h0 := sum_smul_sum_matrix_smul (fun k => ((Q * (dP + A * P)) k j : F)) (P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype) b
  simp only [Matrix.map_apply, Subring.coe_subtype] at h0
  rw [h0, map_sum]
  have hPQf : P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype * Q.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype = 1 := by rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype) (map_one (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype)]
  have lhs : ∑ i, Ut ((P i j : F) • b i) =
      ∑ i, (δ (P i j) + ∑ l, (A i l : F) * (P l j : F)) • b i := by
    have h1 : ∀ i, Ut ((P i j : F) • b i) = δ (P i j) • b i + (P i j : F) • ∑ l, (A l i : F) • b l :=
      fun i => by rw [hUl _ _ (hbV i), hU i]
    simp_rw [h1, Finset.sum_add_distrib, add_smul, Finset.sum_add_distrib]
    congr 1
    have h2 := sum_smul_sum_matrix_smul (fun i => (P i j : F)) (A.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype) b
    simp only [Matrix.map_apply, Subring.coe_subtype] at h2
    exact h2
  rw [lhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have key : (P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype * (Q * (dP + A * P)).map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype) i j = δ (P i j) + ∑ l, (A i l : F) * (P l j : F) := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hPQf, Matrix.one_mul, Matrix.map_apply]
    change (((dP + A * P) i j : AbsoluteGrothendieck.ultrametricUnitBallSubring F) : F) = _
    rw [Matrix.add_apply, Matrix.mul_apply]
    push_cast
    rfl
  rw [← key, Matrix.mul_apply]
  simp

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
