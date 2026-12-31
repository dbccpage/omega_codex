import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.KernelDerivativeBound
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.ReproducingFunction
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.SmoothKernelIntegral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem contDiff_det_of_entries₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] {P : E → Matrix ι ι 𝕂}
    (h : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y => P Y i j) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y => (P Y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem contDiff_matrix_entry₃ (i j : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y : Matrix (Fin N) (Fin N) ℂ => Y i j :=
  (contDiff_apply ℝ ℂ j).comp (contDiff_apply ℝ (Fin N → ℂ) i)

theorem contDiff_pi_entry (i j : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin N → Fin N → ℂ => x i j :=
  (contDiff_apply ℝ ℂ j).comp (contDiff_apply ℝ (Fin N → ℂ) i)

theorem contDiff_one_add_entry (i j : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y : Matrix (Fin N) (Fin N) ℂ => (1 + Y) i j := by
  simp only [Matrix.add_apply]; exact contDiff_const.add (contDiff_matrix_entry₃ i j)

theorem contDiff_adjugate_one_add_entry (i j : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y : Matrix (Fin N) (Fin N) ℂ => (1 + Y).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries₂ fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_one_add_entry a b

theorem contDiff_det_one_add : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y : Matrix (Fin N) (Fin N) ℂ => (1 + Y).det :=
  contDiff_det_of_entries₂ contDiff_one_add_entry

theorem inv_entry (Y : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (1 + Y)⁻¹ i j = ((1 + Y).det)⁻¹ * (1 + Y).adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem contDiffAt_inv_one_add_entry (Y0 : Matrix (Fin N) (Fin N) ℂ) (hY : (1 + Y0).det ≠ 0) (i j : Fin N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Matrix (Fin N) (Fin N) ℂ => (1 + Y)⁻¹ i j) Y0 := by
  simp only [inv_entry]
  exact (contDiff_det_one_add.contDiffAt.inv hY).mul (contDiff_adjugate_one_add_entry i j).contDiffAt

def Lmul (B : Matrix (Fin N) (Fin N) ℂ) : (Fin N → Fin N → ℂ) →ₗ[ℝ] (Fin N → Fin N → ℂ) where
  toFun x := fun i j => (B * Matrix.of x) i j
  map_add' x y := by funext i j; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.real_smul]; ring

theorem Lmul_apply (B : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → Fin N → ℂ) (i j : Fin N) :
    Lmul B x i j = (B * Matrix.of x) i j := rfl

theorem Lmul_mul (A B : Matrix (Fin N) (Fin N) ℂ) : Lmul (A * B) = Lmul A ∘ₗ Lmul B := by
  refine LinearMap.ext fun x => funext fun i => funext fun j => ?_
  simp only [Lmul_apply, LinearMap.comp_apply]
  rw [Matrix.mul_assoc]; rfl

theorem Lmul_one : Lmul (1 : Matrix (Fin N) (Fin N) ℂ) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun i => funext fun j => ?_
  simp [Lmul_apply]

def LeftMulJacobian (Y : Matrix (Fin N) (Fin N) ℂ) : ℝ := LinearMap.det (Lmul (1 + Y))

theorem leftMulJacobian_zero : LeftMulJacobian (0 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  simp [LeftMulJacobian, Lmul_one]

theorem contDiff_leftMulJacobian : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (LeftMulJacobian (N := N)) := by
  let b := Module.finBasis ℝ (Fin N → Fin N → ℂ)
  have e : (LeftMulJacobian (N := N)) = fun Y => (LinearMap.toMatrix b b (Lmul (1 + Y))).det :=
    funext fun Y => (LinearMap.det_toMatrix b _).symm
  rw [e]
  refine contDiff_det_of_entries₂ fun i j => ?_
  simp only [LinearMap.toMatrix_apply]
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun Y : Matrix (Fin N) (Fin N) ℂ => (Lmul (1 + Y) (b j) : Fin N → Fin N → ℂ) := by
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun c => ?_
    simp only [Lmul_apply, Matrix.mul_apply, Matrix.of_apply]
    exact ContDiff.sum fun k _ => (contDiff_one_add_entry a k).mul contDiff_const
  exact (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp hc

theorem det_Lmul_ne (B : Matrix (Fin N) (Fin N) ℂ) (hB : IsUnit B.det) : LinearMap.det (Lmul B) ≠ 0 := by
  intro h0
  have := congrArg LinearMap.det (show Lmul B ∘ₗ Lmul B⁻¹ = LinearMap.id by
    rw [← Lmul_mul, Matrix.mul_nonsing_inv _ hB, Lmul_one])
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

theorem cov (B : Matrix (Fin N) (Fin N) ℂ) (hB : IsUnit B.det) (φ : (Fin N → Fin N → ℂ) → ℂ) :
    ∫ x, φ (Lmul B x) = ((|LinearMap.det (Lmul B)|)⁻¹ : ℝ) • ∫ x, φ x := by
  have h1 : Lmul B ∘ₗ Lmul B⁻¹ = LinearMap.id := by rw [← Lmul_mul, Matrix.mul_nonsing_inv _ hB, Lmul_one]
  have h2 : Lmul B⁻¹ ∘ₗ Lmul B = LinearMap.id := by rw [← Lmul_mul, Matrix.nonsing_inv_mul _ hB, Lmul_one]
  let e : (Fin N → Fin N → ℂ) ≃L[ℝ] (Fin N → Fin N → ℂ) :=
    (LinearEquiv.ofLinearMap (Lmul B) (Lmul B⁻¹) h1 h2).toContinuousLinearEquiv
  have me : MeasurableEmbedding (Lmul B) := e.toHomeomorph.measurableEmbedding
  have : (volume : Measure (Fin N → Fin N → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [← me.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (det_Lmul_ne B hB),
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

end ArtinGaloisProofs.SmoothKernelIntegral
