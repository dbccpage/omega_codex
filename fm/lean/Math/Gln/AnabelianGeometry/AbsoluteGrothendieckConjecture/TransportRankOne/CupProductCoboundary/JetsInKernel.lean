import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.MatrixActionOnJets

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

theorem Z_blk {δ : Fin R → PowerSeries CC} {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} (b : CC)
    (hX : Matrix.vecMul δ X = δ) {u : Fin R ⊕ Fin R → CC} (hu : isKernelOneJet δ u) : isKernelOneJet δ ((oneJetBlockMatrix X b).mulVec u) := by
  have hc : ∀ r', (∑ r, coeff 0 (δ r) * coeff 0 (X r r')) = coeff 0 (δ r') ∧
      (∑ r, (coeff 1 (δ r) * coeff 0 (X r r') + coeff 0 (δ r) * coeff 1 (X r r'))) = coeff 1 (δ r') := by
    intro r'
    have h := congrFun hX r'
    simp only [Matrix.vecMul, dotProduct] at h
    constructor
    · have := congrArg (coeff 0) h
      simpa [map_sum, powerSeries_coeff_zero_mul] using this
    · have := congrArg (coeff 1) h
      simp only [map_sum, powerSeries_coeff_one_mul₂] at this
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · simp only [oneJetBlockMatrix_mulVec_inl, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ r', ∑ r, coeff 0 (δ r) * (coeff 0 (X r r') * u (Sum.inl r')) = coeff 0 (δ r') * u (Sum.inl r') :=
      fun r' => by rw [← (hc r').1, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this]
    exact hu.1
  · simp only [oneJetBlockMatrix_mulVec_inl, oneJetBlockMatrix_mulVec_inr, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have : ∀ r', ∑ r, (coeff 1 (δ r) * (coeff 0 (X r r') * u (Sum.inl r')) + coeff 0 (δ r) *
        ((coeff 1 (X r r') + b * coeff 0 (X r r')) * u (Sum.inl r') + coeff 0 (X r r') * u (Sum.inr r'))) =
        coeff 1 (δ r') * u (Sum.inl r') + coeff 0 (δ r') * u (Sum.inr r') +
          b * (coeff 0 (δ r') * u (Sum.inl r')) := fun r' => by
      rw [← (hc r').1, ← (hc r').2, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu.1, hu.2]
    ring

theorem oneJetMap_mulVec (T X : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) (w : Fin R → PowerSeries CC)
    (hTh : ∀ r, ThetaConnection T (X.mulVec w) r = X.mulVec (fun r' => ThetaConnection T w r' - C b * PowerSeries.X * w r') r)
    (h0 : ∀ r, coeff 0 (ThetaConnection T w r) = coeff 0 (w r)) :
    oneJetMap T (X.mulVec w) = (oneJetBlockMatrix X b).mulVec (oneJetMap T w) := by
  funext i
  rcases i with r | r
  · rw [oneJetMap_inl, oneJetBlockMatrix_mulVec_inl]
    simp only [Matrix.mulVec, dotProduct, map_sum, powerSeries_coeff_zero_mul, oneJetMap_inl]
  · have k1 : ∀ r', coeff 1 (X r r' * (ThetaConnection T w r' - C b * PowerSeries.X * w r')) =
        coeff 0 (X r r') * (coeff 1 (ThetaConnection T w r') - b * coeff 0 (w r')) + coeff 1 (X r r') * coeff 0 (w r') := by
      intro r'
      rw [powerSeries_coeff_one_mul₂, map_sub, map_sub, (coeff_zero_one_C_mul_X_mul b _).1, (coeff_zero_one_C_mul_X_mul b _).2, h0]
      ring
    rw [oneJetMap_inr, oneJetBlockMatrix_mulVec_inr, coeff_dividedConnection, map_sub, hTh r]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    simp only [k1, oneJetMap_inl, oneJetMap_inr, coeff_dividedConnection, map_sub]
    simp only [powerSeries_coeff_one_mul₂]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r' _ => by
      erw [powerSeries_coeff_one_mul₂ (X r r') (w r')]
      ring

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
