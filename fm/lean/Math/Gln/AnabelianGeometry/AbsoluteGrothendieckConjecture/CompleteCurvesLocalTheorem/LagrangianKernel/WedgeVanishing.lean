import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Wedge
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.JetCocycleTriviality.JetIndependence

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality Matrix PowerSeries
noncomputable section

theorem det_add_smul_one_ne_zero_of_cube_eq {K : Type} [Field K] [CharZero K] {N : ℕ} {P : Matrix (Fin N) (Fin N) K} (hP : P * P * P = P)
    (n : ℕ) : (P + ((n : K) + 2) • (1 : Matrix (Fin N) (Fin N) K)).det ≠ 0 := by
  set a : K := (n : K) + 2
  have h1 : (P + a • 1) * (P * P - a • P + (a ^ 2 - 1) • 1) = (a ^ 3 - a) • (1 : Matrix (Fin N) (Fin N) K) := by
    simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, hP]
    module
  have h2 : a ^ 3 - a ≠ 0 := by
    have : a ^ 3 - a = ((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K) * ((n + 3 : ℕ) : K) := by
      simp only [a]; push_cast; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (by omega))
  intro h0
  have h3 := congrArg Matrix.det h1
  rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h3
  exact pow_ne_zero _ h2 h3.symm

theorem eigensection_eq_zero_of_vanish_mod_cube {A K : Type} [CommRing A] [IsDomain A] [Field K] [CharZero K] (π : A →+* K) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) A⟦X⟧) {P : Matrix (Fin N) (Fin N) K}
    (hM : M.map (π.comp (constantCoeff (R := A))) = P) (hP : P * P * P = P) (x : A) (w : Fin N → A⟦X⟧)
    (hw : ∀ i, X * CompatibilityTheory.PowerSeries.derivative A (w i) + (M *ᵥ w) i = (1 + C x * X) * w i)
    (h0 : ∀ t ≤ 2, ∀ i, coeff t (w i) = 0) : w = 0 := by
  have key : ∀ t i, coeff t (w i) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t ≤ 2
      · exact h0 t ht
      obtain ⟨n, rfl⟩ : ∃ n, t = n + 3 := ⟨t - 3, by omega⟩
      have h1 : (M.map (constantCoeff (R := A)) + ((n : A) + 2) • (1 : Matrix (Fin N) (Fin N) A)) *ᵥ
          (fun r => coeff (n + 3) (w r)) = 0 := by
        rw [add_mulVec, smul_mulVec, one_mulVec]
        funext r
        have := congrArg (coeff (n + 3)) (hw r)
        rw [map_add, coeff_succ_X_mul, coeff_derivative, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul,
          coeff_succ_X_mul, ih (n + 2) (by omega), mulVec, dotProduct, map_sum] at this
        simp only [coeff_mul_eq_constantCoeff_mul_of_coeff_eq_zero _ _ _ fun s hs => ih s hs _] at this
        simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply]
        push_cast at this
        linear_combination this
      refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero (fun hd => det_add_smul_one_ne_zero_of_cube_eq hP n ?_) h1)
      have h2 := congrArg π hd
      rw [RingHom.map_det, map_zero] at h2
      rw [← h2, ← hM]
      congr 1
      ext i j
      simp [one_apply, apply_ite π, map_ofNat]
  funext i
  ext t
  simp [key]

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorData p h R)

def shiftedWedgeOperator : Matrix (Fin (R * R)) (Fin (R * R)) (IteratedPowerSeries D.K) := tensorSumShift D.T (1 + kC D.lam * C X)

theorem wedge_cu_ThP (v : Fin R → IteratedPowerSeries D.K) : wg D.cu (ThP D.T v) = ThP (shiftedWedgeOperator D) (wg D.cu v) :=
  wedge_ThP_eq_ThP_wedge D.cusp_eigen_or_tower v

theorem eigQ_iff_eigP_wedge_cu (x : D.K) (v : Fin R → IteratedPowerSeries D.K) : IsPlaneEigenvectorModulo D.T D.cu x v ↔ IsThetaEigenvector (shiftedWedgeOperator D) x (wg D.cu v) :=
  eigQ_iff_eigP_wedge D.cusp_eigen_or_tower x v

theorem exists_cube_eq_self_wedgeOperator_origin : ∃ P : Matrix (Fin (R * R)) (Fin (R * R)) D.K, P * P * P = P ∧
    (shiftedWedgeOperator D).map ((constantCoeff (R := D.K)).comp (constantCoeff (R := D.K⟦X⟧))) = P ∧
    ((shiftedWedgeOperator D).map restrictYZero).map ((RingHom.id D.K).comp (constantCoeff (R := D.K))) = P := by
  have e : D.T.map ((constantCoeff (R := D.K)).comp (constantCoeff (R := D.K⟦X⟧))) = D.T.map fun f => co f 0 0 := by
    ext i j; simp [co]
  have e1 : (shiftedWedgeOperator D).map ((constantCoeff (R := D.K)).comp (constantCoeff (R := D.K⟦X⟧))) =
      tensorSumShift (D.T.map fun f => co f 0 0) 1 := by
    rw [shiftedWedgeOperator, wedgeOperator_map, e]; simp [kC]
  refine ⟨_, wedgeOperator_cube_of_idempotent D.idem, e1, e1 ▸ ?_⟩
  ext i j
  simp only [map_apply, RingHom.comp_apply, RingHom.id_apply, restrictYZero, ← coeff_zero_eq_constantCoeff_apply, coeff_map]

theorem eigP_eq_zero_of_coeff_le_two_eq_zero {x : D.K} {ε : Fin (R * R) → IteratedPowerSeries D.K} (hε : IsThetaEigenvector (shiftedWedgeOperator D) x ε)
    (h0 : ∀ t ≤ 2, ∀ q, coeff t (ε q) = 0) : ε = 0 := by
  obtain ⟨P, h1, h2, -⟩ := exists_cube_eq_self_wedgeOperator_origin D
  exact eigensection_eq_zero_of_vanish_mod_cube _ _ h2 h1 (C x) ε hε h0

theorem line_eigensection_eq_zero_of_coeff_le_two {x : D.K} {ε : Fin (R * R) → D.K⟦X⟧}
    (hε : ∀ q, ThetaConnection ((shiftedWedgeOperator D).map restrictYZero) ε q = (1 + C x * X) * ε q)
    (h0 : ∀ t ≤ 2, ∀ q, coeff t (ε q) = 0) : ε = 0 := by
  obtain ⟨P, h1, -, h2⟩ := exists_cube_eq_self_wedgeOperator_origin D
  exact eigensection_eq_zero_of_vanish_mod_cube _ _ h2 h1 x ε hε h0

theorem ck_ne_zero (σ : D.Γ) : D.ck σ ≠ 0 := fun h0 => by simpa [h0] using D.toPB.norm_ck_eq_one σ

theorem wedge_cu_action (σ : D.Γ) (v : Fin R → IteratedPowerSeries D.K) : wg D.cu (D.U σ *ᵥ fun r => D.a2 σ (v r)) =
    (kC (D.ck σ)⁻¹ : IteratedPowerSeries D.K) • (matrixTensorProduct (D.U σ) (D.U σ) *ᵥ fun q => D.a2 σ (wg D.cu v q)) := by
  rw [show (fun q => D.a2 σ (wg D.cu v q)) = _ from funext (ringHom_map_wedge (D.a2 σ) D.cu v), ← wedge_mulVec_mulVec₂, D.MulVec_cusp_eq_smul,
    wedge_smul_left₂, smul_smul, ← map_mul, inv_mul_cancel₀ (ck_ne_zero D σ), map_one, one_smul]

theorem wedge_cu_contraction_eq_d_mul (v : Fin R → IteratedPowerSeries D.K) (j : Fin R) :
    ∑ i, wg D.cu v (finProdFinEquiv (i, j)) * (D.br (D.δ i) - 1) = D.d v * D.cu j := by
  have := D.classVectorDerivEqZero
  rw [wedge_contraction, show ∑ i, D.cu i * (D.br (D.δ i) - 1) = 0 from this, zero_mul, sub_zero]; rfl

theorem bP_cu_eq_zero₂ {w : Fin R → IteratedPowerSeries D.K} (hw : D.d w = 0) : bP D.Bm D.cu w = 0 := by
  rw [(D.D0 D.cu w D.classVectorDerivEqZero hw).1, (D.D0 w w hw hw).2, map_zero, neg_zero]

theorem wedge_cu_contraction_eq_bP_mul (v : Fin R → IteratedPowerSeries D.K) {w : Fin R → IteratedPowerSeries D.K} (hw : D.d w = 0) (j : Fin R) :
    ∑ i, wg D.cu v (finProdFinEquiv (i, j)) * (D.Bm *ᵥ fun r => io2 (w r)) i = bP D.Bm v w * D.cu j := by
  have := bP_cu_eq_zero₂ D hw
  rw [wedge_contraction, show ∑ i, D.cu i * (D.Bm *ᵥ fun r => io2 (w r)) i = 0 from this, zero_mul, sub_zero]; rfl

theorem exists_cu_ne_zero₂ : ∃ j, D.cu j ≠ 0 := by
  by_contra h0
  push Not at h0
  refine D.omegaLinearIndependent.ne_zero ⟨0, D.h_pos⟩ (funext fun r => ?_)
  have h1 := congrArg (co · 1 0) ((h0 r).symm.trans (D.classVectorEqSum r))
  simp only [D.toPB.lp_co_sum, doubleCoeff_const_mul, PB.br, co_ex] at h1
  have h2 : D.β (∑ a ∈ D.S, D.nn r a • a) = D.β 0 := by
    rw [D.toPB.lp_β0.1, show D.β _ = _ from map_sum (AddMonoidHom.mk' D.β D.toPB.lp_βa) _ _]
    simpa [co, (D.toPB.β_smul _ _).1] using h1.symm
  simpa using congrFun (D.toPB.β_inj h2) ⟨0, D.h_pos⟩

theorem bP_eq_zero_of_wedge_cu_eq_zero {v w : Fin R → IteratedPowerSeries D.K} (hv : wg D.cu v = 0) (hw : D.d w = 0) : bP D.Bm v w = 0 := by
  obtain ⟨j, hj⟩ := exists_cu_ne_zero₂ D
  have := wedge_cu_contraction_eq_bP_mul D v hw j
  simp only [hv, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_right hj

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
