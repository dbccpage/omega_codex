import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.WedgeVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Representatives

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

def shiftedWedgeOperatorAtEveryPrime : Matrix (Fin (R * R)) (Fin (R * R)) (IteratedPowerSeries D.K) := tensorSumShift D.T (1 + kC D.lam * C X)

theorem wedge_cu_ThP_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) : wg D.cu (ThP D.T v) = ThP (shiftedWedgeOperatorAtEveryPrime D) (wg D.cu v) :=
  wedge_ThP_eq_ThP_wedge D.cusp_eigen_or_tower v

theorem eigQ_iff_eigP_wedge_cu_atEveryPrime (x : D.K) (v : Fin R → IteratedPowerSeries D.K) : IsPlaneEigenvectorModulo D.T D.cu x v ↔ IsThetaEigenvector (shiftedWedgeOperatorAtEveryPrime D) x (wg D.cu v) :=
  eigQ_iff_eigP_wedge D.cusp_eigen_or_tower x v

theorem exists_cube_eq_self_wedgeOperator_origin_atEveryPrime : ∃ P : Matrix (Fin (R * R)) (Fin (R * R)) D.K, P * P * P = P ∧
    (shiftedWedgeOperatorAtEveryPrime D).map ((constantCoeff (R := D.K)).comp (constantCoeff (R := D.K⟦X⟧))) = P ∧
    ((shiftedWedgeOperatorAtEveryPrime D).map restrictYZero).map ((RingHom.id D.K).comp (constantCoeff (R := D.K))) = P := by
  have e : D.T.map ((constantCoeff (R := D.K)).comp (constantCoeff (R := D.K⟦X⟧))) = D.T.map fun f => co f 0 0 := by
    ext i j; simp [co]
  have e1 : (shiftedWedgeOperatorAtEveryPrime D).map ((constantCoeff (R := D.K)).comp (constantCoeff (R := D.K⟦X⟧))) =
      tensorSumShift (D.T.map fun f => co f 0 0) 1 := by
    rw [shiftedWedgeOperatorAtEveryPrime, wedgeOperator_map, e]; simp [kC]
  refine ⟨_, wedgeOperator_cube_of_idempotent D.idem, e1, e1 ▸ ?_⟩
  ext i j
  simp only [map_apply, RingHom.comp_apply, RingHom.id_apply, restrictYZero, ← coeff_zero_eq_constantCoeff_apply, coeff_map]

theorem ck_ne_zero_atEveryPrime (σ : D.Γ) : D.ck σ ≠ 0 := fun h0 => by simpa [h0] using D.toPBAtEveryPrime.norm_ck_eq_one σ

theorem wedge_cu_action_atEveryPrime (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : wg D.cu (D.U σ *ᵥ fun r => D.a2 σ (v r)) =
    (kC (D.ck σ)⁻¹ : IteratedPowerSeries D.K) • (matrixTensorProduct (D.U σ) (D.U σ) *ᵥ fun q => D.a2 σ (wg D.cu v q)) := by
  rw [show (fun q => D.a2 σ (wg D.cu v q)) = _ from funext (ringHom_map_wedge (D.a2 σ) D.cu v), ← wedge_mulVec_mulVec₂, D.MulVec_cusp_eq_smul,
    wedge_smul_left₂, smul_smul, ← map_mul, inv_mul_cancel₀ (ck_ne_zero_atEveryPrime D σ), map_one, one_smul]

theorem wedge_cu_contraction_eq_d_mul_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) (j : Fin R) :
    ∑ i, wg D.cu v (finProdFinEquiv (i, j)) * (D.br (D.δ i) - 1) = D.d v * D.cu j := by
  have := D.classVectorDerivEqZero
  rw [wedge_contraction, show ∑ i, D.cu i * (D.br (D.δ i) - 1) = 0 from this, zero_mul, sub_zero]; rfl

theorem bP_cu_eq_zero₂_atEveryPrime {w : Fin R → IteratedPowerSeries D.K} (hw : D.d w = 0) : bP D.Bm D.cu w = 0 := by
  rw [(D.D0 D.cu w D.classVectorDerivEqZero hw).1, (D.D0 w w hw hw).2, map_zero, neg_zero]

theorem wedge_cu_contraction_eq_bP_mul_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) {w : Fin R → IteratedPowerSeries D.K} (hw : D.d w = 0) (j : Fin R) :
    ∑ i, wg D.cu v (finProdFinEquiv (i, j)) * (D.Bm *ᵥ fun r => io2 (w r)) i = bP D.Bm v w * D.cu j := by
  have := bP_cu_eq_zero₂_atEveryPrime D hw
  rw [wedge_contraction, show ∑ i, D.cu i * (D.Bm *ᵥ fun r => io2 (w r)) i = 0 from this, zero_mul, sub_zero]; rfl

theorem exists_cu_ne_zero₂_atEveryPrime : ∃ j, D.cu j ≠ 0 := by
  by_contra h0
  push Not at h0
  refine D.omegaLinearIndependent.ne_zero ⟨0, D.h_pos⟩ (funext fun r => ?_)
  have h1 := congrArg (co · 1 0) ((h0 r).symm.trans (D.classVectorEqSum r))
  simp only [D.toPBAtEveryPrime.lp_co_sum, doubleCoeff_const_mul, PBAtEveryPrime.br, co_ex] at h1
  have h2 : D.β (∑ a ∈ D.S, D.nn r a • a) = D.β 0 := by
    rw [D.toPBAtEveryPrime.lp_β0.1, show D.β _ = _ from map_sum (AddMonoidHom.mk' D.β D.toPBAtEveryPrime.lp_βa) _ _]
    simpa [co, (D.toPBAtEveryPrime.β_smul _ _).1] using h1.symm
  simpa using congrFun (D.toPBAtEveryPrime.β_inj h2) ⟨0, D.h_pos⟩

theorem bP_eq_zero_of_wedge_cu_eq_zero_atEveryPrime {v w : Fin R → IteratedPowerSeries D.K} (hv : wg D.cu v = 0) (hw : D.d w = 0) : bP D.Bm v w = 0 := by
  obtain ⟨j, hj⟩ := exists_cu_ne_zero₂_atEveryPrime D
  have := wedge_cu_contraction_eq_bP_mul_atEveryPrime D v hw j
  simp only [hv, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_right hj

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
