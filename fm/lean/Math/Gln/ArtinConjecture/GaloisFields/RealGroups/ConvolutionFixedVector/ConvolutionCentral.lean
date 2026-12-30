import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.CentralConvolution
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.KernelDerivativeBound
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory Filter Topology
open scoped Kronecker
noncomputable section
namespace ArtinGaloisProofs.TestFunctionConvolution₂
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev ComplexMatrixType (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev ComplexCoordinateVector (N : ℕ) := Fin N → Fin N → ℂ

theorem isAddHaarMeasure_volume_entries (N : ℕ) : (volume : Measure (ComplexCoordinateVector N)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

def two (A B : ComplexMatrixType N) : ComplexCoordinateVector N →ₗ[ℂ] ComplexCoordinateVector N where
  toFun x := fun i j => (A * Matrix.of x * B) i j
  map_add' x y := by
    funext i j
    show (A * (Matrix.of x + Matrix.of y) * B) i j = (A * Matrix.of x * B) i j + (A * Matrix.of y * B) i j
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' r x := by
    funext i j
    show (A * (r • Matrix.of x) * B) i j = r • (A * Matrix.of x * B) i j
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem of_two (A B : ComplexMatrixType N) (x : ComplexCoordinateVector N) : Matrix.of (two A B x) = A * Matrix.of x * B := rfl

theorem det_two (A B : ComplexMatrixType N) : LinearMap.det (two A B) = A.det ^ N * B.det ^ N := by
  have e : LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin N) (Fin N)) (Matrix.stdBasis ℂ (Fin N) (Fin N))
      (show ComplexMatrixType N →ₗ[ℂ] ComplexMatrixType N from two A B) = A ⊗ₖ Bᵀ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
    show (A * (Matrix.single k l (1 : ℂ)) * B) i j = A i k * B l j
    simp [Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq, ite_and]
  have h : LinearMap.det (show ComplexMatrixType N →ₗ[ℂ] ComplexMatrixType N from two A B) = A.det ^ N * B.det ^ N := by
    rw [← LinearMap.det_toMatrix (Matrix.stdBasis ℂ (Fin N) (Fin N)), e,
      Matrix.det_kronecker, Matrix.det_transpose, Fintype.card_fin]
  exact h

theorem two_comp (A B C E : ComplexMatrixType N) (x : ComplexCoordinateVector N) : two A B (two C E x) = two (A * C) (E * B) x :=
  Matrix.of.injective (by simp only [of_two, Matrix.mul_assoc])

theorem cov (A B : ComplexMatrixType N) (hA : IsUnit A.det) (hB : IsUnit B.det) (φ : ComplexMatrixType N → ℂ) :
    ∫ x : ComplexCoordinateVector N, φ (A * Matrix.of x * B) =
      (((Complex.normSq (A.det ^ N * B.det ^ N))⁻¹ : ℝ) : ℂ) * ∫ x : ComplexCoordinateVector N, φ (Matrix.of x) := by
  have := isAddHaarMeasure_volume_entries N
  have hl : ∀ x, two A B (two A⁻¹ B⁻¹ x) = x := fun x => by
    rw [two_comp, Matrix.mul_nonsing_inv _ hA, Matrix.nonsing_inv_mul _ hB]
    exact Matrix.of.injective (by rw [of_two, Matrix.one_mul, Matrix.mul_one])
  have hr : ∀ x, two A⁻¹ B⁻¹ (two A B x) = x := fun x => by
    rw [two_comp, Matrix.nonsing_inv_mul _ hA, Matrix.mul_nonsing_inv _ hB]
    exact Matrix.of.injective (by rw [of_two, Matrix.one_mul, Matrix.mul_one])
  let L : ComplexCoordinateVector N →ₗ[ℝ] ComplexCoordinateVector N := (two A B).restrictScalars ℝ
  let e : ComplexCoordinateVector N ≃L[ℝ] ComplexCoordinateVector N := (LinearEquiv.ofLinearMap L ((two A⁻¹ B⁻¹).restrictScalars ℝ)
    (LinearMap.ext hl) (LinearMap.ext hr)).toContinuousLinearEquiv
  have me : MeasurableEmbedding L := e.toHomeomorph.measurableEmbedding
  have hd : LinearMap.det L = Complex.normSq (A.det ^ N * B.det ^ N) := by
    rw [LinearMap.det_restrictScalars, det_two, Algebra.norm_complex_apply]
  have h0 : 0 < Complex.normSq (A.det ^ N * B.det ^ N) :=
    Complex.normSq_pos.2 (mul_ne_zero (pow_ne_zero _ hA.ne_zero) (pow_ne_zero _ hB.ne_zero))
  have key : ∫ x, φ (Matrix.of (L x)) = ((Complex.normSq (A.det ^ N * B.det ^ N))⁻¹ : ℝ) • ∫ x : ComplexCoordinateVector N, φ (Matrix.of x) := by
    rw [← me.integral_map (g := fun x => φ (Matrix.of x)), Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hd]; exact h0.ne'),
      integral_smul_measure, hd, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, abs_of_pos h0]
  rw [Complex.real_smul] at key
  exact key

def wt (M : ComplexMatrixType N) : ℂ := (((Complex.normSq M.det ^ N)⁻¹ : ℝ) : ℂ)

theorem wt_eq (M : ComplexMatrixType N) : ((‖M.det‖ : ℂ) ^ (-(2 * (N : ℂ)))) = wt M := by
  rw [wt, Complex.normSq_eq_norm_sq, ← pow_mul, Complex.cpow_neg, show (2 * (N : ℂ)) = ((2 * N : ℕ) : ℂ) by push_cast; ring,
    Complex.cpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]

theorem cov_left (A : ComplexMatrixType N) (hA : IsUnit A.det) (φ : ComplexMatrixType N → ℂ) :
    ∫ x : ComplexCoordinateVector N, φ (A * Matrix.of x) = wt A * ∫ x : ComplexCoordinateVector N, φ (Matrix.of x) := by
  have h := cov A 1 hA (by simp) φ
  simp only [Matrix.mul_one, Matrix.det_one, one_pow, mul_one, map_pow] at h
  exact h

theorem wt_mul (A B : ComplexMatrixType N) : wt (A * B) = wt A * wt B := by
  simp [wt, Matrix.det_mul, mul_pow, mul_inv, mul_comm]

theorem contDiff_det_of_entries₃ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ComplexMatrixType N}
    (h : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y => P Y i j) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun Y => (P Y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem contDiff_matrix_entry₄ (i j : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ComplexCoordinateVector N => Matrix.of x i j :=
  (contDiff_apply ℝ ℂ j).comp (contDiff_apply ℝ (Fin N → ℂ) i)

theorem contDiffAt_inv_entry (x : ComplexCoordinateVector N) (hx : (Matrix.of x).det ≠ 0) (i j : Fin N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ComplexCoordinateVector N => (Matrix.of x)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine ((contDiff_det_of_entries₃ contDiff_matrix_entry₄).contDiffAt.inv hx).mul (ContDiff.contDiffAt ?_)
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries₃ fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_matrix_entry₄ a b

theorem contDiffAt_weight (x : ComplexCoordinateVector N) (hx : (Matrix.of x).det ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ComplexCoordinateVector N => wt (Matrix.of x)) x := by
  have hd := (contDiff_det_of_entries₃ (P := fun x : ComplexCoordinateVector N => Matrix.of x) contDiff_matrix_entry₄)
  have hn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ComplexCoordinateVector N => Complex.normSq (Matrix.of x).det := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp hd).mul (Complex.reCLM.contDiff.comp hd)).add
      ((Complex.imCLM.contDiff.comp hd).mul (Complex.imCLM.contDiff.comp hd))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((hn.pow N).contDiffAt.inv (pow_ne_zero _ (Complex.normSq_pos.2 hx).ne'))

def Ker (h₁ h₂ : ComplexMatrixType N → ℂ) (p : ComplexMatrixType N × ComplexCoordinateVector N) : ℂ :=
  h₁ (Matrix.of p.2) * h₂ ((Matrix.of p.2)⁻¹ * p.1) * wt (Matrix.of p.2)

theorem conv_eq (h₁ h₂ : ComplexMatrixType N → ℂ) (y : ComplexMatrixType N) : ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂ y = ∫ x : ComplexCoordinateVector N, Ker h₁ h₂ (y, x) := by
  unfold ArtinGalois.EllipticWhittakerLocal.matrixConvolution Ker
  simp only [wt_eq]

def SupportCoordinateSet (h : ComplexMatrixType N → ℂ) : Set (ComplexCoordinateVector N) := (fun M : ComplexMatrixType N => (fun i j => M i j : ComplexCoordinateVector N)) '' tsupport h

theorem isCompact_SX {h : ComplexMatrixType N → ℂ} (hc : HasCompactSupport h) : IsCompact (SupportCoordinateSet h) :=
  hc.image (continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i))

theorem mem_supportCoordinateSet {h : ComplexMatrixType N → ℂ} {x : ComplexCoordinateVector N} (hx : Matrix.of x ∈ tsupport h) : x ∈ SupportCoordinateSet h := ⟨_, hx, rfl⟩

def PP (h₁ h₂ : ComplexMatrixType N → ℂ) : Set (ComplexMatrixType N) := (fun q : ComplexMatrixType N × ComplexMatrixType N => q.1 * q.2) '' (tsupport h₁ ×ˢ tsupport h₂)

theorem isCompact_PP {h₁ h₂ : ComplexMatrixType N → ℂ} (hc₁ : HasCompactSupport h₁) (hc₂ : HasCompactSupport h₂) :
    IsCompact (PP h₁ h₂) :=
  (hc₁.prod hc₂).image (continuous_fst.matrix_mul continuous_snd)

theorem PP_subset_isUnit_det {h₁ h₂ : ComplexMatrixType N → ℂ} (ht₁ : ArtinGalois.EllipticWhittakerLocal.TestGL h₁) (ht₂ : ArtinGalois.EllipticWhittakerLocal.TestGL h₂) :
    PP h₁ h₂ ⊆ {x | IsUnit x.det} := by
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  show IsUnit (a * b).det
  rw [Matrix.det_mul]
  exact IsUnit.mul (show IsUnit a.det from ht₁.2.2 ha) (show IsUnit b.det from ht₂.2.2 hb)

theorem Ker_zero {h₁ h₂ : ComplexMatrixType N → ℂ} (ht₁ : ArtinGalois.EllipticWhittakerLocal.TestGL h₁) (p : ComplexMatrixType N × ComplexCoordinateVector N) (hp : Ker h₁ h₂ p ≠ 0) :
    p.1 ∈ PP h₁ h₂ ∧ p.2 ∈ SupportCoordinateSet h₁ := by
  simp only [Ker, mul_ne_zero_iff] at hp
  have hx : Matrix.of p.2 ∈ tsupport h₁ := subset_tsupport _ hp.1.1
  refine ⟨⟨(Matrix.of p.2, (Matrix.of p.2)⁻¹ * p.1), ⟨hx, subset_tsupport _ hp.1.2⟩, ?_⟩, mem_supportCoordinateSet hx⟩
  show Matrix.of p.2 * ((Matrix.of p.2)⁻¹ * p.1) = p.1
  exact Matrix.mul_nonsing_inv_cancel_left _ _ (ht₁.2.2 hx)

theorem contDiff_convolutionKernel {h₁ h₂ : ComplexMatrixType N → ℂ} (ht₁ : ArtinGalois.EllipticWhittakerLocal.TestGL h₁) (ht₂ : ArtinGalois.EllipticWhittakerLocal.TestGL h₂) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ker h₁ h₂) := by
  have hof : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ComplexMatrixType N × ComplexCoordinateVector N => Matrix.of q.2 :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun j => (contDiff_matrix_entry₄ i j).comp contDiff_snd
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : Matrix.of p.2 ∈ tsupport h₁
  · have hd : (Matrix.of p.2).det ≠ 0 := IsUnit.ne_zero (ht₁.2.2 hp)
    have hQ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ComplexMatrixType N × ComplexCoordinateVector N => (Matrix.of q.2)⁻¹ * q.1) p := by
      refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun k _ => ((contDiffAt_inv_entry p.2 hd i k).comp p contDiffAt_snd).mul
        (((contDiff_apply ℝ ℂ j).comp (contDiff_apply ℝ (Fin N → ℂ) k)).contDiffAt.comp p contDiffAt_fst)
    exact ((ht₁.1.comp hof).contDiffAt.mul (ht₂.1.contDiffAt.comp p hQ)).mul
      ((contDiffAt_weight p.2 hd).comp p contDiffAt_snd)
  · have e : h₁ =ᶠ[𝓝 (Matrix.of p.2)] 0 := notMem_tsupport_iff_eventuallyEq.1 hp
    have e2 : Ker h₁ h₂ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hof.continuous.continuousAt.preimage_mem_nhds e] with q hq
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Pi.zero_apply] at hq
      simp [Ker, hq]
    exact contDiffAt_const.congr_of_eventuallyEq e2

theorem contDiff_matrixConvolution {h₁ h₂ : ComplexMatrixType N → ℂ} (ht₁ : ArtinGalois.EllipticWhittakerLocal.TestGL h₁) (ht₂ : ArtinGalois.EllipticWhittakerLocal.TestGL h₂) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂) := by
  have := isAddHaarMeasure_volume_entries N
  have hK := contDiff_convolutionKernel ht₁ ht₂
  have hcs : HasCompactSupport (Ker h₁ h₂) :=
    HasCompactSupport.intro ((isCompact_PP ht₁.2.1 ht₂.2.1).prod (isCompact_SX ht₁.2.1)) fun p hp => by
      by_contra hne
      exact hp (Ker_zero ht₁ p hne)
  have hb : ∀ m : ℕ, ∃ M, ∀ p, ‖iteratedFDeriv ℝ m (Ker h₁ h₂) p‖ ≤ M := fun m =>
    (hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv m)
  have hS := isCompact_SX ht₁.2.1
  have hf : Integrable ((SupportCoordinateSet h₁).indicator fun _ => (1 : ℂ)) (volume : Measure (ComplexCoordinateVector N)) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.isClosed.measurableSet
  have e : ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂ = fun y => ∫ x, Ker h₁ h₂ (y, x) * (SupportCoordinateSet h₁).indicator (fun _ => (1 : ℂ)) x := by
    funext y
    rw [conv_eq]
    congr 1; ext x
    by_cases hx : x ∈ SupportCoordinateSet h₁
    · rw [Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      by_contra hne
      exact hx (Ker_zero ht₁ (y, x) hne).2
  rw [e]
  exact (ArtinGaloisProofs.SmoothKernelIntegral.hasFTaylorSeriesUpTo_integral_kernel hK hb hf).contDiff

theorem conv_test {h₁ h₂ : ComplexMatrixType N → ℂ} (ht₁ : ArtinGalois.EllipticWhittakerLocal.TestGL h₁) (ht₂ : ArtinGalois.EllipticWhittakerLocal.TestGL h₂) :
    ArtinGalois.EllipticWhittakerLocal.TestGL (ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂) := by
  have hP := isCompact_PP ht₁.2.1 ht₂.2.1
  have hs : Function.support (ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂) ⊆ PP h₁ h₂ := by
    intro y hy
    by_contra hn
    refine hy ?_
    rw [conv_eq, integral_eq_zero_of_ae]
    refine ae_of_all _ fun x => ?_
    by_contra hne
    exact hn (Ker_zero ht₁ (y, x) hne).1
  have ht : tsupport (ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂) ⊆ PP h₁ h₂ := closure_minimal hs hP.isClosed
  exact ⟨contDiff_matrixConvolution ht₁ ht₂, hP.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans (PP_subset_isUnit_det ht₁ ht₂)⟩

theorem isUnitaryConjInvariant_convolution {h₁ h₂ : ComplexMatrixType N → ℂ} (k₁ : ArtinGalois.EllipticWhittakerLocal.IsUnitaryConjInvariant h₁) (k₂ : ArtinGalois.EllipticWhittakerLocal.IsUnitaryConjInvariant h₂) :
    ArtinGalois.EllipticWhittakerLocal.IsUnitaryConjInvariant (ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂) := by
  intro k hk y
  have hk' : star k * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk
  have hk2 : k * star k = 1 := Matrix.mem_unitaryGroup_iff.1 hk
  have hd : k.det * (star k).det = 1 := by rw [← Matrix.det_mul, hk2, Matrix.det_one]
  have hu : IsUnit k.det := .of_mul_eq_one _ hd
  have hu' : IsUnit (star k).det := .of_mul_eq_one k.det (by rw [mul_comm]; exact hd)
  have hi : k⁻¹ = star k := Matrix.inv_eq_right_inv hk2
  have hi' : (star k)⁻¹ = k := Matrix.inv_eq_right_inv hk'
  have hc := cov k (star k) hu hu' fun M => h₁ M * h₂ (M⁻¹ * (k * y * star k)) * wt M
  rw [← mul_pow, hd] at hc
  simp only [one_pow, map_one, inv_one, Complex.ofReal_one, one_mul] at hc
  rw [conv_eq, conv_eq]
  refine hc.symm.trans ?_
  congr 1; ext x
  have e : (k * Matrix.of x * star k)⁻¹ * (k * y * star k) = k * ((Matrix.of x)⁻¹ * y) * star k := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi, hi']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star k) k, hk', Matrix.one_mul]
  have ew : wt (k * Matrix.of x * star k) = wt (Matrix.of x) := by
    rw [wt_mul, wt_mul, mul_right_comm, ← wt_mul, hk2]
    simp [wt]
  rw [k₁ k hk, e, k₂ k hk, ew]
  rfl

end ArtinGaloisProofs.TestFunctionConvolution₂
