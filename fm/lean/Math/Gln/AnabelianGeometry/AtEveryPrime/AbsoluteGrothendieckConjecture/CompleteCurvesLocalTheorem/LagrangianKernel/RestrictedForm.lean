import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.RestrictedForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.Jets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem co_bP_one_zero_symm_atEveryPrime {v v' : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) (hv' : D.d v' = 0) :
    co (bP D.Bm v v') 1 0 = co (bP D.Bm v' v) 1 0 := by
  have e : ∀ f : IteratedPowerSeries D.K, co (-f) 1 0 = -co f 1 0 := fun f => by simp [co]
  rw [(D.D0 v v' hv hv').1, e, planeCoeff_planeInvolution]
  simp

theorem b0_cu0_res0_eq_zero_atEveryPrime {v : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) :
    b0 D.Bm D.cu0 (fun r => restrictYZero (v r)) = 0 ∧ b0 D.Bm (fun r => restrictYZero (v r)) D.cu0 = 0 := by
  have h1 := (D.D0 v v hv hv).2
  have h2 := (D.D0 D.cu v D.classVectorDerivEqZero hv).1
  rw [h1, map_zero, neg_zero] at h2
  exact ⟨(res0_bP_eq_b0₂ D.Bm D.cu v).symm.trans (by rw [h2, map_zero]),
    (res0_bP_eq_b0₂ D.Bm v D.cu).symm.trans (by rw [h1, map_zero])⟩

theorem co_bP_eq_zero_of_res0_wedge_eq_zero_atEveryPrime {v v' : Fin R → IteratedPowerSeries D.K} (hv' : D.d v' = 0) (h0 : ∀ q, restrictYZero (wg D.cu v q) = 0) :
    co (bP D.Bm v v') 1 0 = 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (co_cu_first_order_eigenvectors_atEveryPrime D).1
  have hr' : D.cu0 r ≠ 0 := fun h1 => hr (by
    have h2 := coeff_restrictYZero (D.cu r) 1
    rw [show restrictYZero (D.cu r) = 0 from h1, map_zero] at h2
    exact h2.symm)
  have h1 : wg D.cu0 (fun r => restrictYZero (v r)) = 0 := funext fun q => by
    have h2 := h0 q
    simp only [wg, map_sub, map_mul] at h2
    simp only [wg, ConstantClassModuloVectorDataAtEveryPrime.cu0, Pi.zero_apply, h2]
  have h3 := b0_eq_zero_of_wedge_eq_zero D.Bm hr' h1 (b0_cu0_res0_eq_zero_atEveryPrime D hv').1
  have h4 := coeff_restrictYZero (bP D.Bm v v') 1
  rw [res0_bP_eq_b0₂ D.Bm v v', h3, map_zero] at h4
  exact h4.symm

theorem co_bP_eq_zero_of_co_wedge_eq_zero_atEveryPrime {v v' : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) (hv' : D.d v' = 0) (h1 : ∀ q, co (wg D.cu v q) 1 0 = 0)
    (h1' : ∀ q, co (wg D.cu v' q) 1 0 = 0) : co (bP D.Bm v v') 1 0 = 0 := by
  obtain ⟨c0, -, -⟩ := co_cu_first_order_eq_sum_atEveryPrime D
  have e0 : ∀ f : IteratedPowerSeries D.K, PowerSeries.constantCoeff (restrictYZero f) = co f 0 0 := fun f => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictYZero]
  have : ∀ r, ∃ z, D.cu0 r = PowerSeries.X * z := fun r => PowerSeries.X_dvd_iff.2 ((e0 _).trans (c0 r))
  choose ρ hρ using this
  have hρ' : D.cu0 = (PowerSeries.X : PowerSeries D.K) • ρ := funext hρ
  have e1 : ∀ r, PowerSeries.constantCoeff (ρ r) = co (D.cu r) 1 0 := fun r => by
    rw [← coeff_restrictYZero, show restrictYZero (D.cu r) = _ from hρ r, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have e2 : ∀ u : Fin R → IteratedPowerSeries D.K, (∀ q, co (wg D.cu u q) 1 0 = 0) → ∃ c : D.K, ∀ r,
      PowerSeries.constantCoeff (restrictYZero (u r)) = c * PowerSeries.constantCoeff (ρ r) := fun u hu => by
    obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_comm_entries (x := fun r => co (u r) 0 0) (co_cu_first_order_eigenvectors_atEveryPrime D).1
      (wedge_eq_zero_iff.1 (funext fun q => (co_wedge_first_order c0 u q).2.1.symm.trans (hu q)))
    exact ⟨c, fun r => by rw [e0, e1]; exact congrFun hc r⟩
  obtain ⟨c, hc⟩ := e2 v h1
  obtain ⟨c', hc'⟩ := e2 v' h1'
  rw [← coeff_restrictYZero, res0_bP_eq_b0₂]
  exact coeff_one_b0_eq_zero D.Bm hc hc' (hρ' ▸ (b0_cu0_res0_eq_zero_atEveryPrime D hv').1) (hρ' ▸ (b0_cu0_res0_eq_zero_atEveryPrime D hv).2) (hρ' ▸ (b0_cu0_res0_eq_zero_atEveryPrime D D.classVectorDerivEqZero).1)

theorem res0_wedge_eq_zero_of_eigQ_atEveryPrime {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu D.x v) (h1 : ∀ q, co (wg D.cu v q) 1 0 = 0)
    (h2 : ∀ q, co (wg D.cu v q) 2 0 = 0) (q : Fin (R * R)) : restrictYZero (wg D.cu v q) = 0 := by
  have key : ∀ k q, co (wg D.cu v q) k 0 = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | _ | _ | k
    · exact fun q => (co_wedge_first_order (co_cu_first_order_eq_sum_atEveryPrime D).1 v q).1
    · exact h1
    · exact h2
    · have h3 := wedgeOperator_mulVec_leading_co_wedge_atEveryPrime D hv (i := k + 3) (j := 0) fun q i' _ j' _ hh => by
        rw [show j' = 0 by omega]; exact ih i' (by omega) q
      have h4 := congrArg (· *ᵥ fun q => co (wg D.cu v q) (k + 3) 0) (wedgeOperator_cube_of_idempotent (P := operatorMatrixAtOriginAtEveryPrime D) D.idem)
      simp only [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul] at h4
      intro q
      have h5 := congrFun h4 q
      simp only [Pi.smul_apply, smul_eq_mul] at h5
      have h6 : (((k + 1) * (k + 2) * (k + 3) : ℕ) : D.K) * co (wg D.cu v q) (k + 3) 0 = 0 := by
        push_cast at h5 ⊢
        linear_combination -h5
      exact (mul_eq_zero.1 h6).resolve_left (Nat.cast_ne_zero.2 (by positivity))
  ext k
  rw [coeff_restrictYZero, key, map_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
