import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.DerivativesDecay
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.ParametricDerivative
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.DerivativeWordDecay
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev ComplexMatrixSpace₂ (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev GLs (N : ℕ) : Set (ComplexMatrixSpace₂ N) := {M | IsUnit M.det}

instance borelSpace_realOrthogonalGroup (N : ℕ) : BorelSpace (Matrix.orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩

theorem orthogonalGroup_entry_mul_self_le_one₂ {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ) (i j : Fin N) :
    A i j * A i j ≤ 1 := by
  have h : ∑ k, A i k * A i k = 1 := by
    have := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 hA) i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  rw [← h]
  exact Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)

instance orthogonalGroup_compactSpace : CompactSpace (Matrix.orthogonalGroup (Fin N) ℝ) := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have : ((Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ))) = {A | A * Aᵀ = 1} := by
      ext A; exact Matrix.mem_orthogonalGroup_iff (Fin N) ℝ
    rw [this]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have := orthogonalGroup_entry_mul_self_le_one₂ hA i j
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

def orthogonalToComplexMatrix (o : Matrix.orthogonalGroup (Fin N) ℝ) : ComplexMatrixSpace₂ N := (o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)

theorem norm_det_orthogonal_complexify₂ (o : Matrix.orthogonalGroup (Fin N) ℝ) : ‖(orthogonalToComplexMatrix o).det‖ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2
  have hd := congrArg det h
  rw [det_mul, det_transpose, det_one] at hd
  have : (orthogonalToComplexMatrix o).det = (((o : Matrix (Fin N) (Fin N) ℝ).det : ℝ) : ℂ) := by
    rw [orthogonalToComplexMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h0 := abs_nonneg ((o : Matrix (Fin N) (Fin N) ℝ).det)
  have h1 : |(o : Matrix (Fin N) (Fin N) ℝ).det| ^ 2 = 1 := by rw [sq_abs, sq, hd]
  nlinarith

theorem isUnit_det_orthogonal_complexify (o : Matrix.orthogonalGroup (Fin N) ℝ) : IsUnit (orthogonalToComplexMatrix o).det :=
  isUnit_iff_ne_zero.2 fun h => by simpa [h] using norm_det_orthogonal_complexify₂ o

theorem continuous_oc : Continuous (orthogonalToComplexMatrix (N := N)) := by
  unfold orthogonalToComplexMatrix; exact continuous_subtype_val.matrix_map (continuous_algebraMap ℝ ℂ)

theorem isOpen_GL : IsOpen (GLs N) := by
  have : GLs N = (fun M : ComplexMatrixSpace₂ N => M.det) ⁻¹' {x | x ≠ 0} := by ext M; simp [GLs, isUnit_iff_ne_zero]
  rw [this]; exact isOpen_ne.preimage (continuous_id.matrix_det)

def OrthogonalLeftMulMap (g : ComplexMatrixSpace₂ N) (o : Matrix.orthogonalGroup (Fin N) ℝ) :=
  clmOf (E := ComplexMatrixSpace₂ N) (LinearMap.mulLeft ℝ (orthogonalToComplexMatrix o * g))

theorem Lm_apply (g : ComplexMatrixSpace₂ N) (o : Matrix.orthogonalGroup (Fin N) ℝ) (M : ComplexMatrixSpace₂ N) : OrthogonalLeftMulMap g o M = orthogonalToComplexMatrix o * g * M := rfl

theorem Lm_cont (g : ComplexMatrixSpace₂ N) : Continuous (OrthogonalLeftMulMap g) :=
  continuous_clm_apply.2 fun y => by
    show Continuous fun o => orthogonalToComplexMatrix o * g * y
    exact (continuous_oc.matrix_mul continuous_const).matrix_mul continuous_const

theorem Lm_GL {g : ComplexMatrixSpace₂ N} (hg : IsUnit g.det) : ∀ o, ∀ M ∈ GLs N, OrthogonalLeftMulMap g o M ∈ GLs N := fun o M hM => by
  simp only [GLs, Set.mem_ofPred_eq] at hM ⊢
  rw [Lm_apply, det_mul, det_mul]
  exact ((isUnit_det_orthogonal_complexify o).mul hg).mul hM

def OrthogonalGroupIntegral (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (v : ComplexMatrixSpace₂ N → ℂ) (g : ComplexMatrixSpace₂ N) : ComplexMatrixSpace₂ N → ℂ :=
  fun M => ∫ o, v (orthogonalToComplexMatrix o * g * M) ∂μ

theorem orthogonalAverage_eq_integral (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (v : ComplexMatrixSpace₂ N → ℂ) (g : ComplexMatrixSpace₂ N) :
    OrthogonalGroupIntegral μ v g = fun M => ∫ o, v (OrthogonalLeftMulMap g o M) * 1 ∂μ := by
  funext M; exact integral_congr_ae (.of_forall fun o => (mul_one (v (orthogonalToComplexMatrix o * g * M))).symm)

theorem contDiffOn_Gf (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ] {v : ComplexMatrixSpace₂ N → ℂ}
    (hv : ContDiffOn ℝ ∞ v (GLs N)) {g : ComplexMatrixSpace₂ N} (hg : IsUnit g.det) : ContDiffOn ℝ ∞ (OrthogonalGroupIntegral μ v g) (GLs N) := by
  rw [orthogonalAverage_eq_integral, contDiffOn_infty]
  intro n
  exact contDiffOn_parametric_integral₂ μ (Lm_cont g) isOpen_GL isOpen_GL (Lm_GL hg) n hv continuous_const

theorem Gf_rightDerivative_eq_fderiv (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ] {v : ComplexMatrixSpace₂ N → ℂ}
    (hv : ContDiffOn ℝ ∞ v (GLs N)) {g : ComplexMatrixSpace₂ N} (hg : IsUnit g.det) (Z M : ComplexMatrixSpace₂ N) (hM : M ∈ GLs N) :
    OrthogonalGroupIntegral μ (ArtinGalois.EllipticWhittakerLocal.rightDeriv₂ Z v) g M = fderiv ℝ (OrthogonalGroupIntegral μ v g) M (M * Z) := by
  obtain ⟨hd, hc⟩ := int_hasFDeriv μ (Lm_cont g) isOpen_GL isOpen_GL (Lm_GL hg) hv
    (continuous_const (y := (1 : ℂ))) M hM
  have hI : Integrable (fun y => (1 : ℂ) • (fderiv ℝ v (OrthogonalLeftMulMap g y M)).comp (OrthogonalLeftMulMap g y)) μ := by
    exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)
  rw [show fderiv ℝ (OrthogonalGroupIntegral μ v g) M = ∫ y, (1 : ℂ) • (fderiv ℝ v (OrthogonalLeftMulMap g y M)).comp (OrthogonalLeftMulMap g y) ∂μ from by
      rw [orthogonalAverage_eq_integral μ v g]; exact hd.fderiv]
  refine Eq.trans ?_ (ContinuousLinearMap.integral_apply hI (M * Z)).symm
  unfold OrthogonalGroupIntegral
  refine integral_congr_ae (.of_forall fun o => ?_)
  have hu : IsUnit (orthogonalToComplexMatrix o * g * M).det := Lm_GL hg o M hM
  show ArtinGalois.EllipticWhittakerLocal.rightDeriv₂ Z v (orthogonalToComplexMatrix o * g * M) = _
  rw [show ArtinGalois.EllipticWhittakerLocal.rightDeriv₂ Z v (orthogonalToComplexMatrix o * g * M) = fderiv ℝ v (orthogonalToComplexMatrix o * g * M) (orthogonalToComplexMatrix o * g * M * Z) from if_pos hu,
    mul_assoc (orthogonalToComplexMatrix o * g) M Z]
  exact (one_smul ℂ _).symm

theorem contDiffOn_rightDerivative {v : ComplexMatrixSpace₂ N → ℂ} (hv : ContDiffOn ℝ ∞ v (GLs N)) (Z : ComplexMatrixSpace₂ N) :
    ContDiffOn ℝ ∞ (ArtinGalois.EllipticWhittakerLocal.rightDeriv₂ Z v) (GLs N) := by
  have hR : ContDiff ℝ ∞ (fun x : ComplexMatrixSpace₂ N => x * Z) :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ Z)).contDiff
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ v x (x * Z)) (GLs N) :=
    (hv.fderiv_of_isOpen isOpen_GL (by simp)).clm_apply hR.contDiffOn
  refine h1.congr fun x hx => ?_
  simp only [ArtinGalois.EllipticWhittakerLocal.rightDeriv₂, if_pos (show IsUnit x.det from hx)]

theorem contDiffOn_word {v : ComplexMatrixSpace₂ N → ℂ} (hv : ContDiffOn ℝ ∞ v (GLs N)) :
    ∀ Zs : List (ComplexMatrixSpace₂ N), ContDiffOn ℝ ∞ (ArtinGalois.EllipticWhittakerLocal.word Zs v) (GLs N)
  | [] => hv
  | Z :: Zs => contDiffOn_rightDerivative (contDiffOn_word hv Zs) Z

end ArtinGaloisProofs.DerivativeWordDecay
