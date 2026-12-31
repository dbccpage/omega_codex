import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.ConnectionEigenspaces

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}
variable (Hp : (Fin R → PowerSeries CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)

theorem isThetaEigenvectorWith_mulVec {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b y : CC}
    {w : Fin R → PowerSeries CC} (hHol : ∀ w, Hp w → Hp (X.mulVec w))
    (hThX : ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) (hw : isThetaEigenvectorWith Hp T y w) :
    isThetaEigenvectorWith Hp T (y - b) (X.mulVec w) := by
  refine ⟨hHol w hw.1, fun r => ?_⟩
  · rw [hThX]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_sub]
    ring

theorem mulVec_mem_kernelEigenSum {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC}
    (hHol : ∀ w, Hp w → Hp (X.mulVec w)) (hX : Matrix.vecMul δ X = δ)
    (hThX : ∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) :
    ∀ w ∈ kernelEigenSum Hp T δ, X.mulVec w ∈ kernelEigenSum Hp T δ :=
  semilinear_mem_kernelEigenSum Hp T δ X.mulVecLin.toAddMonoidHom id (fun c w => Matrix.mulVec_smul X c w)
    fun y w hw hd => mem_kernelEigenSum_of_eigenvector Hp T δ (isThetaEigenvectorWith_mulVec Hp T hHol (hThX w hd) hw)
      (by show δ ⬝ᵥ X.mulVec w = 0; rw [Matrix.dotProduct_mulVec, hX, hd])

theorem nabla_mulVec_of_mem_kernelEigenSum {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC}
    (hThX : ∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T (X.mulVec w) = X.mulVec (ThetaConnection T w - (C b * PowerSeries.X) • w)) :
    ∀ w ∈ kernelEigenSum Hp T δ, dividedConnection T (X.mulVec w) = X.mulVec (dividedConnection T w - b • w) := by
  intro w hw
  have h0 := coeff_zero_theta_of_mem_kernelEigenSum Hp T δ w hw
  have hd := dotProduct_eq_zero_of_mem_kernelEigenSum Hp T δ w hw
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

theorem nabla_exp_smul_of_mem_kernelEigenSum (y : CC) : ∀ w ∈ kernelEigenSum Hp T δ, dividedConnection T (es y • w) = es y • (dividedConnection T w + y • w) := by
  intro w hw
  have h0 := coeff_zero_theta_of_mem_kernelEigenSum Hp T δ w hw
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

theorem ev_exp_smul_of_mem_kernelEigenSum (y : CC) : ∀ w ∈ kernelEigenSum Hp T δ, oneJetMap T (es y • w) = oneJetMap T w := by
  intro w hw
  have e0 : coeff 0 (es y) = 1 := by simp [es, coeff_rescale, coeff_exp]
  have e1 : coeff 1 (es y) = y := by simp [es, coeff_rescale, coeff_exp]
  funext i
  rcases i with r | r
  · simp [oneJetMap_inl, powerSeries_coeff_zero_mul, e0]
  · rw [oneJetMap_inr, oneJetMap_inr, nabla_exp_smul_of_mem_kernelEigenSum Hp T δ y w hw]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, powerSeries_coeff_zero_mul, powerSeries_coeff_one_mul₂, e0, e1, map_add,
      map_smul]
    ring

theorem act_mem_kernelEigenSum (σ : CC ≃+* CC) (hσ : ∀ w, Hp w → Hp (coeffAutAction σ w))
    (hT : ∀ i j n, σ (coeff n (T i j)) = coeff n (T i j)) (hδ : ∀ i n, σ (coeff n (δ i)) = coeff n (δ i)) :
    ∀ w ∈ kernelEigenSum Hp T δ, coeffAutAction σ w ∈ kernelEigenSum Hp T δ :=
  semilinear_mem_kernelEigenSum Hp T δ (coeffAutAction σ) σ (coeffAutAction_smul σ) fun y w hw hd => by
    refine mem_kernelEigenSum_of_eigenvector Hp T δ (y := σ y) ⟨hσ w hw.1, fun r => ?_⟩ ?_
    · rw [act_Th σ T hT, coeffAutAction_apply, coeffAutAction_apply, hw.2 r, map_mul, map_add, map_one, map_mul, map_C, map_X]
      rfl
    · have := congrArg (map σ.toRingHom) hd
      simp only [dotProduct, map_sum, map_mul, map_zero, map_eq_self_of_coeff_fixed σ (hδ _)] at this
      simpa [dotProduct, coeffAutAction_apply] using this

theorem exp_smul_mem_kernelEigenSum (y : CC) (hy : ∀ w, Hp w → Hp (es y • w)) : ∀ w ∈ kernelEigenSum Hp T δ, es y • w ∈ kernelEigenSum Hp T δ :=
  semilinear_mem_kernelEigenSum Hp T δ { toFun := fun w => es y • w, map_zero' := smul_zero _, map_add' := smul_add _ } id
    (fun c w => smul_comm _ _ _) fun x w hw hd =>
      mem_kernelEigenSum_of_eigenvector Hp T δ (y := x + y) ⟨hy w hw.1, fun i => by
        show ThetaConnection T (es y • w) i = _ * (es y * w i)
        rw [thetaOperator_smul₂, eigensection_derivative_es, hw.2, map_add]
        ring⟩ (by show δ ⬝ᵥ (es y • w) = 0; rw [dotProduct_smul, hd, smul_zero])

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
