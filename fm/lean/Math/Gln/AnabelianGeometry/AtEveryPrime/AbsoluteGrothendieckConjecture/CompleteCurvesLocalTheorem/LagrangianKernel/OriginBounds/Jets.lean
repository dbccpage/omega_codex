import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.Jets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

def operatorMatrixAtOriginAtEveryPrime : Matrix (Fin R) (Fin R) D.K := D.T.map fun f => co f 0 0

def jetWedgeOperatorAtEveryPrime : Matrix (Fin (R * R)) (Fin (R * R)) (IteratedPowerSeries D.K) :=
  tensorSumShift D.T (1 + kC D.lam * PowerSeries.C PowerSeries.X)

def padicIntToFieldAtEveryPrime : ℤ_[p] →+* D.K := D.io.comp (GaussFieldAbelConverse.zc p)

theorem co_one_add_lam_mul_C_X_origin_atEveryPrime : co (1 + kC D.lam * PowerSeries.C PowerSeries.X : IteratedPowerSeries D.K) 0 0 = 1 := by simp [co, kC]

theorem wedgeOperator_map_co_origin_atEveryPrime : (jetWedgeOperatorAtEveryPrime D).map (fun f => co f 0 0) = tensorSumShift (operatorMatrixAtOriginAtEveryPrime D) 1 := by
  have h1 := co_one_add_lam_mul_C_X_origin_atEveryPrime D
  simp only [operatorMatrixAtOriginAtEveryPrime, coeff_zero_zero_eq_valueAtOrigin] at h1 ⊢
  rw [← h1]
  exact wedgeOperator_map (S := IteratedPowerSeries D.K) (S' := D.K) valueAtOrigin _ _

theorem co_cu_first_order_eq_sum_atEveryPrime : (∀ r, co (D.cu r) 0 0 = 0) ∧
    (∀ r, co (D.cu r) 1 0 = ∑ i, D.β (Pi.single i 1) * padicIntToFieldAtEveryPrime D (∑ a ∈ D.S, D.nn r a * a i)) ∧
    (∀ r, co (D.cu r) 0 1 = ∑ i, D.γ (Pi.single i 1) * padicIntToFieldAtEveryPrime D (∑ a ∈ D.S, D.nn r a * a i)) := by
  have e : ∀ r i j, co (D.cu r) i j = ∑ a ∈ D.S, padicIntToFieldAtEveryPrime D (D.nn r a) * co (ex (D.β a) (D.γ a)) i j := fun r i j => by
    rw [D.classVectorEqSum, planeCoeff_finset_sum]
    simp only [doubleCoeff_const_mul]
    rfl
  have e2 : ∀ (b : (Fin h → ℤ_[p]) → D.K), (∀ a, b a = ∑ i, padicIntToFieldAtEveryPrime D (a i) * b (Pi.single i 1)) → ∀ r,
      ∑ a ∈ D.S, padicIntToFieldAtEveryPrime D (D.nn r a) * b a = ∑ i, b (Pi.single i 1) * padicIntToFieldAtEveryPrime D (∑ a ∈ D.S, D.nn r a * a i) :=
    fun b hb r => by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hb a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · simp [e, co_ex, ← map_sum, D.nn_0]
  · rw [← e2 D.β D.β_lin]; simp [e, co_ex]
  · rw [← e2 D.γ D.γ_lin]; simp [e, co_ex]

theorem linearIndependent_map_sum_nn_mul_atEveryPrime {L : Type} [Field L] (φ : D.K →+* L) :
    LinearIndependent L fun (i : Fin h) (r : Fin R) => φ (padicIntToFieldAtEveryPrime D (∑ a ∈ D.S, D.nn r a * a i)) := by
  let _ : Algebra ℤ_[p] L := (φ.comp (padicIntToFieldAtEveryPrime D)).toAlgebra
  have _ : FaithfulSMul ℤ_[p] L := (faithfulSMul_iff_algebraMap_injective _ _).2 (φ.injective.comp
    ((injective_iff_map_eq_zero (padicIntToFieldAtEveryPrime D)).2 fun a ha => norm_eq_zero.1 ((D.norm_embedding_padicInt a).symm.trans (norm_eq_zero.2 ha))))
  exact (linearIndependent_algebraMap_comp_iff (R := ℤ_[p]) (S := L)
    (v := fun (i : Fin h) (r : Fin R) => ∑ a ∈ D.S, D.nn r a * a i)).2 D.omegaLinearIndependent

theorem co_cu_first_order_eigenvectors_atEveryPrime : (fun r => co (D.cu r) 1 0) ≠ 0 ∧ operatorMatrixAtOriginAtEveryPrime D *ᵥ (fun r => co (D.cu r) 1 0) = 0 ∧
    operatorMatrixAtOriginAtEveryPrime D *ᵥ (fun r => co (D.cu r) 0 1) = fun r => co (D.cu r) 0 1 := by
  obtain ⟨c0, c1, -⟩ := co_cu_first_order_eq_sum_atEveryPrime D
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · have h1 := Fintype.linearIndependent_iff.1 (linearIndependent_map_sum_nn_mul_atEveryPrime D (RingHom.id _)) (fun i => D.β (Pi.single i 1))
      (funext fun r => by rw [Finset.sum_apply]; exact (c1 r).symm.trans (congrFun h0 r)) ⟨0, D.h_pos⟩
    have h2 := congrFun (D.β_inj (h1.trans D.lp_β0.1.symm)) ⟨0, D.h_pos⟩
    simp at h2
  · have := originValue_mulVec_leading_co (co_one_add_lam_mul_C_X_origin_atEveryPrime D) (congrFun D.cusp_eigen_or_tower) (i := 1) (j := 0) fun q i' _ j' _ hh => by
      rw [show i' = 0 by omega, show j' = 0 by omega, c0]
    simpa [operatorMatrixAtOriginAtEveryPrime] using this
  · have := originValue_mulVec_leading_co (co_one_add_lam_mul_C_X_origin_atEveryPrime D) (congrFun D.cusp_eigen_or_tower) (i := 0) (j := 1) fun q i' _ j' _ hh => by
      rw [show i' = 0 by omega, show j' = 0 by omega, c0]
    simpa [operatorMatrixAtOriginAtEveryPrime] using this

theorem wedgeOperator_mulVec_leading_co_wedge_atEveryPrime {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu D.x v) {i j : ℕ}
    (h0 : ∀ q, ∀ i' ≤ i, ∀ j' ≤ j, i' + j' < i + j → co (wg D.cu v q) i' j' = 0) :
    tensorSumShift (operatorMatrixAtOriginAtEveryPrime D) 1 *ᵥ (fun q => co (wg D.cu v q) i j) = (1 - (i : D.K)) • fun q => co (wg D.cu v q) i j := by
  rw [← wedgeOperator_map_co_origin_atEveryPrime]
  exact originValue_mulVec_leading_co (co_one_add_kC_mul_X_origin D.x) ((eigQ_iff_eigP_wedge D.cusp_eigen_or_tower D.x v).1 hv) h0

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
