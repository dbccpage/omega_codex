import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.EigensectionModule

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
variable (β0 : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)

theorem dividedConnection_eq_mk (w : Fin R → PowerSeries CC) (r : Fin R) :
    dividedConnection T w r = mk fun n => coeff (n + 1) (ThetaConnection T w r - w r) := rfl

theorem Th_eq_add_X_mul_dividedConnection {w : Fin R → PowerSeries CC} {r : Fin R} (h0 : coeff 0 (ThetaConnection T w r) = coeff 0 (w r)) :
    ThetaConnection T w r = w r + X * dividedConnection T w r := by
  have e := eq_X_mul_shift_add_const (ThetaConnection T w r - w r)
  have c0 : constantCoeff (ThetaConnection T w r - w r) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
  rw [c0, map_zero, add_zero, ← dividedConnection_eq_mk] at e
  rw [← e]
  ring

theorem eig_mulVec (hc : holomorphicClosureProperties β0) {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b y : CC}
    {w : Fin R → PowerSeries CC} (hHol : ∀ r r', Hol β0 (X r r'))
    (hThX : ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) (hw : IsEig β0 T y w) :
    IsEig β0 T (y - b) (X.mulVec w) := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact sum_mem fun r' _ => (holomorphicSubring hc).mul_mem (hHol r r') (hw.1 r')
  · rw [hThX]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_sub]
    ring

theorem vecMul_inv {X X' : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hXX' : X * X' = 1)
    (hX : Matrix.vecMul δ X = δ) : Matrix.vecMul δ X' = δ := by
  rw [← hX, Matrix.vecMul_vecMul, hXX', Matrix.vecMul_one, hX]

theorem Th_mulVec_inverse_shift {X X' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC} (hXX' : X * X' = 1)
    (hX'X : X' * X = 1) (hX : Matrix.vecMul δ X = δ)
    (hThX : ∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w))
    (w : Fin R → PowerSeries CC) (hw : δ ⬝ᵥ w = 0) :
    ThetaConnection T (X'.mulVec w) = X'.mulVec (ThetaConnection T w - (C (-b) * PowerSeries.X) • w) := by
  have hv : δ ⬝ᵥ X'.mulVec w = 0 := by
    rw [Matrix.dotProduct_mulVec, vecMul_inv δ hXX' hX, hw]
  have e := hThX _ hv
  rw [Matrix.mulVec_mulVec, hXX', Matrix.one_mulVec] at e
  have e2 := congrArg X'.mulVec e
  rw [Matrix.mulVec_mulVec, hX'X, Matrix.one_mulVec] at e2
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, e2, map_neg, neg_mul, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem N_mulVec (hc : holomorphicClosureProperties β0) {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC}
    (hHol : ∀ r r', Hol β0 (X r r')) (hX : Matrix.vecMul δ X = δ)
    (hThX : ∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) :
    ∀ w ∈ kernelEigensectionModule β0 T δ, X.mulVec w ∈ kernelEigensectionModule β0 T δ :=
  kernelEigensectionModule_map_mem β0 T δ X.mulVecLin.toAddMonoidHom id (fun c w => Matrix.mulVec_smul X c w)
    fun y w hw hd => mem_kernelEigensectionModule_of_isEig β0 T δ (eig_mulVec β0 T hc hHol (hThX w hd) hw)
      (by show δ ⬝ᵥ X.mulVec w = 0; rw [Matrix.dotProduct_mulVec, hX, hd])

theorem dividedConnection_mulVec {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC}
    (hThX : ∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) :
    ∀ w ∈ kernelEigensectionModule β0 T δ, dividedConnection T (X.mulVec w) = X.mulVec (dividedConnection T w - b • w) := by
  intro w hw
  have h0 := N_c0 β0 T δ w hw
  have hd := dotProduct_eq_zero_of_mem_kernelEigensectionModule β0 T δ w hw
  funext r
  ext n
  rw [coeff_dividedConnection, congrFun (hThX w hd) r]
  have key : (X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) r - (X.mulVec w) r =
      PowerSeries.X * (X.mulVec (dividedConnection T w - b • w)) r := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Th_eq_add_X_mul_dividedConnection T (h0 _), smul_eq_C_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    ring
  rw [key, coeff_succ_X_mul]

theorem dividedConnection_expSeries_smul (y : CC) : ∀ w ∈ kernelEigensectionModule β0 T δ, dividedConnection T (es y • w) = es y • (dividedConnection T w + y • w) := by
  intro w hw
  have h0 := N_c0 β0 T δ w hw
  funext r
  ext n
  rw [coeff_dividedConnection]
  have key : ThetaConnection T (es y • w) r - (es y • w) r = PowerSeries.X * (es y • (dividedConnection T w + y • w)) r := by
    have e1 : ThetaConnection T (es y • w) r = PowerSeries.X * (C y * es y * w r) + es y * ThetaConnection T w r := by
      rw [thetaOperator_smul₂ T (es y) w r, eigensection_derivative_es]
      ring
    rw [e1, Th_eq_add_X_mul_dividedConnection T (h0 r)]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, smul_eq_C_mul]
    ring
  rw [key, coeff_succ_X_mul]

theorem jetMap_expSeries_smul (y : CC) : ∀ w ∈ kernelEigensectionModule β0 T δ, oneJetMap T (es y • w) = oneJetMap T w := by
  intro w hw
  have e0 : coeff 0 (es y) = 1 := by simp [es, coeff_rescale, coeff_exp]
  have e1 : coeff 1 (es y) = y := by simp [es, coeff_rescale, coeff_exp]
  funext i
  rcases i with r | r
  · simp [oneJetMap_inl, powerSeries_coeff_zero_mul, e0]
  · rw [oneJetMap_inr, oneJetMap_inr, dividedConnection_expSeries_smul β0 T δ y w hw]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, powerSeries_coeff_zero_mul, powerSeries_coeff_one_mul₂, e0, e1, map_add,
      map_smul]
    ring

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
