import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.KoszulLinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.DivisibleCombination

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix
noncomputable section

section Co
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {N : ℕ}

theorem co_mul_of_lower_co_eq_zero (f g : IteratedPowerSeries K) {i j : ℕ} (hg : ∀ i' ≤ i, ∀ j' ≤ j, i' + j' < i + j → co g i' j' = 0) :
    co (f * g) i j = co f 0 0 * co g i j := by
  rw [co_mul, Finset.sum_eq_single (0, i), Finset.sum_eq_single (0, j)]
  · rintro ⟨a, b⟩ hp hne
    have h1 : a + b = j := mem_antidiagonal_iff_add_eq.1 hp
    have h2 : ¬ (a = 0 ∧ b = j) := fun h => hne (by rw [h.1, h.2])
    rw [hg i le_rfl b (by omega) (by omega), mul_zero]
  · intro h; exact absurd (mem_antidiagonal_iff_add_eq.2 (by simp)) h
  · rintro ⟨a, b⟩ hp hne
    have h1 : a + b = i := mem_antidiagonal_iff_add_eq.1 hp
    have h2 : ¬ (a = 0 ∧ b = i) := fun h => hne (by rw [h.1, h.2])
    refine Finset.sum_eq_zero fun q hq => ?_
    have h3 := mem_antidiagonal_iff_add_eq.1 hq
    rw [hg b (by omega) q.2 (by omega) (by omega), mul_zero]
  · intro h; exact absurd (mem_antidiagonal_iff_add_eq.2 (by simp)) h

theorem originValue_mulVec_leading_co {T : Matrix (Fin N) (Fin N) (IteratedPowerSeries K)} {μ : IteratedPowerSeries K} {w : Fin N → IteratedPowerSeries K} (hμ : co μ 0 0 = 1)
    (hw : ∀ q, ThP T w q = μ * w q) {i j : ℕ} (h0 : ∀ q, ∀ i' ≤ i, ∀ j' ≤ j, i' + j' < i + j → co (w q) i' j' = 0) :
    T.map (fun f => co f 0 0) *ᵥ (fun q => co (w q) i j) = (1 - (i : K)) • fun q => co (w q) i j := by
  funext q
  have h : PlaneEulerOperator (w q) + ∑ l, T q l * w l = μ * w q := hw q
  have h1 := congrArg (co · i j) h
  simp only [planeCoeff_add₂, planeCoeff_planeEulerOperator, planeCoeff_finset_sum, fun f q => co_mul_of_lower_co_eq_zero f (w q) (h0 q), hμ] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h1

theorem co_sub_plane (f g : IteratedPowerSeries K) (i j : ℕ) : co (f - g) i j = co f i j - co g i j := by simp [co]

theorem co_wedge_first_order {c : Fin N → IteratedPowerSeries K} (hc : ∀ r, co (c r) 0 0 = 0) (v : Fin N → IteratedPowerSeries K) (q : Fin (N * N)) :
    co (wg c v q) 0 0 = 0 ∧ co (wg c v q) 1 0 = wg (fun r => co (c r) 1 0) (fun r => co (v r) 0 0) q ∧
      co (wg c v q) 0 1 = wg (fun r => co (c r) 0 1) (fun r => co (v r) 0 0) q := by
  simp [wg, co_sub_plane, coeff_mul_zero_zero, coeff_mul_one_zero, coeff_mul_zero_one, hc]

theorem co_one_add_kC_mul_X_origin (x : K) : co (1 + kC x * PowerSeries.X : IteratedPowerSeries K) 0 0 = 1 := by simp [co]

theorem wedge_first_order_co_origin_eq_zero {T : Matrix (Fin N) (Fin N) (IteratedPowerSeries K)} {c v : Fin N → IteratedPowerSeries K} {x : K} (hc : ∀ r, co (c r) 0 0 = 0)
    (hv : IsPlaneEigenvectorModulo T c x v) :
    wg (fun r => co (c r) 1 0) (T.map (fun f => co f 0 0) *ᵥ (fun r => co (v r) 0 0) - fun r => co (v r) 0 0) = 0 ∧
    wg (fun r => co (c r) 0 1) (T.map (fun f => co f 0 0) *ᵥ (fun r => co (v r) 0 0) - fun r => co (v r) 0 0) = 0 := by
  have e : (T.map (fun f => co f 0 0) *ᵥ (fun r => co (v r) 0 0) - fun r => co (v r) 0 0) =
      fun r => co ((ThP T v - (1 + kC x * PowerSeries.X : IteratedPowerSeries K) • v) r) 0 0 := by
    funext r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ThP, Matrix.mulVec, dotProduct, co_sub_plane, coeff_mul_zero_zero,
      co_one_add_kC_mul_X_origin, planeCoeff_add₂ (PlaneEulerOperator _), planeCoeff_planeEulerOperator, planeCoeff_finset_sum, Matrix.map_apply]
    simp
  rw [e]
  refine ⟨funext fun q => ?_, funext fun q => ?_⟩
  · rw [← (co_wedge_first_order hc _ q).2.1, show wg c _ = 0 from hv]; simp [co]
  · rw [← (co_wedge_first_order hc _ q).2.2, show wg c _ = 0 from hv]; simp [co]
end Co

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorData p h R)

def operatorMatrixAtOrigin : Matrix (Fin R) (Fin R) D.K := D.T.map fun f => co f 0 0
def jetWedgeOperator : Matrix (Fin (R * R)) (Fin (R * R)) (IteratedPowerSeries D.K) :=
  tensorSumShift D.T (1 + kC D.lam * PowerSeries.C PowerSeries.X)
def padicIntToField : ℤ_[p] →+* D.K := D.io.comp (GaussFieldAbelConverse.zc p)

theorem co_one_add_lam_mul_C_X_origin : co (1 + kC D.lam * PowerSeries.C PowerSeries.X : IteratedPowerSeries D.K) 0 0 = 1 := by simp [co, kC]

theorem wedgeOperator_map_co_origin : (jetWedgeOperator D).map (fun f => co f 0 0) = tensorSumShift (operatorMatrixAtOrigin D) 1 := by
  have h1 := co_one_add_lam_mul_C_X_origin D
  simp only [operatorMatrixAtOrigin, coeff_zero_zero_eq_valueAtOrigin] at h1 ⊢
  rw [← h1]
  exact wedgeOperator_map (S := IteratedPowerSeries D.K) (S' := D.K) valueAtOrigin _ _

theorem co_cu_first_order_eq_sum : (∀ r, co (D.cu r) 0 0 = 0) ∧
    (∀ r, co (D.cu r) 1 0 = ∑ i, D.β (Pi.single i 1) * padicIntToField D (∑ a ∈ D.S, D.nn r a * a i)) ∧
    (∀ r, co (D.cu r) 0 1 = ∑ i, D.γ (Pi.single i 1) * padicIntToField D (∑ a ∈ D.S, D.nn r a * a i)) := by
  have e : ∀ r i j, co (D.cu r) i j = ∑ a ∈ D.S, padicIntToField D (D.nn r a) * co (ex (D.β a) (D.γ a)) i j := fun r i j => by
    rw [D.classVectorEqSum, planeCoeff_finset_sum]
    simp only [doubleCoeff_const_mul]
    rfl
  have e2 : ∀ (b : (Fin h → ℤ_[p]) → D.K), (∀ a, b a = ∑ i, padicIntToField D (a i) * b (Pi.single i 1)) → ∀ r,
      ∑ a ∈ D.S, padicIntToField D (D.nn r a) * b a = ∑ i, b (Pi.single i 1) * padicIntToField D (∑ a ∈ D.S, D.nn r a * a i) :=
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

theorem linearIndependent_map_sum_nn_mul {L : Type} [Field L] (φ : D.K →+* L) :
    LinearIndependent L fun (i : Fin h) (r : Fin R) => φ (padicIntToField D (∑ a ∈ D.S, D.nn r a * a i)) := by
  let _ : Algebra ℤ_[p] L := (φ.comp (padicIntToField D)).toAlgebra
  have _ : FaithfulSMul ℤ_[p] L := (faithfulSMul_iff_algebraMap_injective _ _).2 (φ.injective.comp
    ((injective_iff_map_eq_zero (padicIntToField D)).2 fun a ha => norm_eq_zero.1 ((D.norm_embedding_padicInt a).symm.trans (norm_eq_zero.2 ha))))
  exact (linearIndependent_algebraMap_comp_iff (R := ℤ_[p]) (S := L)
    (v := fun (i : Fin h) (r : Fin R) => ∑ a ∈ D.S, D.nn r a * a i)).2 D.omegaLinearIndependent

theorem co_cu_first_order_eigenvectors : (fun r => co (D.cu r) 1 0) ≠ 0 ∧ operatorMatrixAtOrigin D *ᵥ (fun r => co (D.cu r) 1 0) = 0 ∧
    operatorMatrixAtOrigin D *ᵥ (fun r => co (D.cu r) 0 1) = fun r => co (D.cu r) 0 1 := by
  obtain ⟨c0, c1, -⟩ := co_cu_first_order_eq_sum D
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · have h1 := Fintype.linearIndependent_iff.1 (linearIndependent_map_sum_nn_mul D (RingHom.id _)) (fun i => D.β (Pi.single i 1))
      (funext fun r => by rw [Finset.sum_apply]; exact (c1 r).symm.trans (congrFun h0 r)) ⟨0, D.h_pos⟩
    have h2 := congrFun (D.β_inj (h1.trans D.lp_β0.1.symm)) ⟨0, D.h_pos⟩
    simp at h2
  · have := originValue_mulVec_leading_co (co_one_add_lam_mul_C_X_origin D) (congrFun D.cusp_eigen_or_tower) (i := 1) (j := 0) fun q i' _ j' _ hh => by
      rw [show i' = 0 by omega, show j' = 0 by omega, c0]
    simpa [operatorMatrixAtOrigin] using this
  · have := originValue_mulVec_leading_co (co_one_add_lam_mul_C_X_origin D) (congrFun D.cusp_eigen_or_tower) (i := 0) (j := 1) fun q i' _ j' _ hh => by
      rw [show i' = 0 by omega, show j' = 0 by omega, c0]
    simpa [operatorMatrixAtOrigin] using this

theorem wedgeOperator_mulVec_leading_co_wedge {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu D.x v) {i j : ℕ}
    (h0 : ∀ q, ∀ i' ≤ i, ∀ j' ≤ j, i' + j' < i + j → co (wg D.cu v q) i' j' = 0) :
    tensorSumShift (operatorMatrixAtOrigin D) 1 *ᵥ (fun q => co (wg D.cu v q) i j) = (1 - (i : D.K)) • fun q => co (wg D.cu v q) i j := by
  rw [← wedgeOperator_map_co_origin]
  exact originValue_mulVec_leading_co (co_one_add_kC_mul_X_origin D.x) ((eigQ_iff_eigP_wedge D.cusp_eigen_or_tower D.x v).1 hv) h0

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
