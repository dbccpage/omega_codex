import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ActionDeterminant
import Gln.ArtinConjecture.GaloisFields.Analysis.WedgeProduct.Leibniz
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

theorem contDiff_det_of_entries₆ {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ContDiff ℝ ∞ fun y => A y i j) : ContDiff ℝ ∞ fun y => (A y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA _ _)

theorem det_line {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    HasDerivAt (fun t : ℝ => (A + (t : ℂ) • M).det) (A.det * (A⁻¹ * M).trace) 0 := by
  set P := (1 + (Polynomial.X : Polynomial ℂ) • (A⁻¹ * M).map Polynomial.C).det.divX.divX
  have e : (fun t : ℝ => (A + (t : ℂ) • M).det) =
      fun t : ℝ => A.det * (1 + (A⁻¹ * M).trace * (t : ℂ) + P.eval (t : ℂ) * (t : ℂ) ^ 2) := by
    funext t
    have : A + (t : ℂ) • M = A * (1 + (t : ℂ) • (A⁻¹ * M)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA,
        Matrix.one_mul]
    rw [this, Matrix.det_mul, Matrix.det_one_add_smul]
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hP : HasDerivAt (fun t : ℝ => P.eval (t : ℂ)) (P.derivative.eval ((0 : ℝ) : ℂ)) 0 :=
    (Polynomial.hasDerivAt P _).comp_ofReal
  have h2 := hP.mul (h1.pow 2)
  refine ((((h1.const_mul ((A⁻¹ * M).trace)).const_add 1).add h2).const_mul A.det).congr_deriv ?_
  simp

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem contDiff_hermitianMatrix_entry (σ : X.Φ) (a b : Fin N) : ContDiff ℝ ∞ fun y : X.H => hm (y σ) a b := by
  have h1 : ContDiff ℝ ∞ fun y : X.H => (y σ a b + y σ b a) / 2 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun y : X.H => (y σ a b - y σ b a) / 2 := by fun_prop
  have := (Complex.ofRealCLM.contDiff.comp h1).add ((contDiff_const (c := I)).mul (Complex.ofRealCLM.contDiff.comp h2))
  simpa [hm] using this

theorem contDiff_det_hermitianMatrix (σ : X.Φ) : ContDiff ℝ ∞ fun y : X.H => (hm (y σ)).det :=
  contDiff_det_of_entries₆ _ fun a b => contDiff_hermitianMatrix_entry X σ a b

theorem contDiff_coneDet : ContDiff ℝ ∞ X.detProduct₂ := by
  have : X.detProduct₂ = fun y => ∏ σ, (hm (y σ)).det.re := rfl
  rw [this]
  exact contDiff_prod fun σ _ => Complex.reCLM.contDiff.comp (contDiff_det_hermitianMatrix X σ)

theorem fderiv_detσ (σ : X.Φ) {y : X.H} (hy : IsUnit (hm (y σ)).det) (h : X.H) :
    fderiv ℝ (fun y : X.H => (hm (y σ)).det) y h = (hm (y σ)).det * ((hm (y σ))⁻¹ * hm (h σ)).trace := by
  have hd : DifferentiableAt ℝ (fun y : X.H => (hm (y σ)).det) y :=
    ((contDiff_det_hermitianMatrix X σ).differentiable (by simp)) y
  have hl : HasDerivAt (fun t : ℝ => y + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have e : ((fun y : X.H => (hm (y σ)).det) ∘ fun t : ℝ => y + t • h) =
      fun t : ℝ => (hm (y σ) + (t : ℂ) • hm (h σ)).det := by
    funext t
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, hermitianMatrix_add₅, hermitianMatrix_smul₄]
  rw [e] at h1
  exact h1.unique (det_line _ _ hy)

theorem dlog_im (y h : X.H) : (X.dlog y h).im = 0 := by
  have key : ∀ σ : X.Φ, star ((hm (y σ))⁻¹ * hm (h σ)).trace = ((hm (y σ))⁻¹ * hm (h σ)).trace := by
    intro σ
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hermitianMatrix_conjTranspose, hermitianMatrix_conjTranspose,
      Matrix.trace_mul_comm]
  have : star (X.dlog y h) = X.dlog y h := by
    simp only [Setup.dlog, star_sum, key]
  exact Complex.conj_eq_iff_im.1 this

theorem dlog_real (y h : X.H) : ((X.dlog y h).re : ℂ) = X.dlog y h :=
  Complex.ext (by simp) (by simp [dlog_im])

theorem det_real {y : X.H} (hy : y ∈ X.cone) (σ : X.Φ) : (((hm (y σ)).det.re : ℝ) : ℂ) = (hm (y σ)).det := by
  have h := (hy σ).det_pos
  exact Complex.ext (by simp) (by simp [(Complex.pos_iff.1 h).2])

theorem detσ_pos {y : X.H} (hy : y ∈ X.cone) (σ : X.Φ) : 0 < (hm (y σ)).det.re :=
  (Complex.pos_iff.1 (hy σ).det_pos).1

def dlogContinuousLinearMap (y : X.H) : X.H →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (dlogDetLinearMap X y)

theorem dlogContinuousLinearMap_apply (y v : X.H) : dlogContinuousLinearMap X y v = X.dlog y v := rfl

theorem hasFDerivAt_dete_dlog {y : X.H} (hy : y ∈ X.cone) :
    HasFDerivAt X.detProduct₂ (X.detProduct₂ y • Complex.reCLM.comp (dlogContinuousLinearMap X y)) y := by
  have hu : ∀ σ : X.Φ, IsUnit (hm (y σ)).det := fun σ => (hy σ).det_pos.ne'.isUnit
  have hd : ∀ σ ∈ (Finset.univ : Finset X.Φ), HasFDerivAt (fun y : X.H => (hm (y σ)).det.re)
      (Complex.reCLM.comp (fderiv ℝ (fun y : X.H => (hm (y σ)).det) y)) y := fun σ _ =>
    Complex.reCLM.hasFDerivAt.comp y (((contDiff_det_hermitianMatrix X σ).differentiable (by simp)) y).hasFDerivAt
  refine (HasFDerivAt.finsetProd hd).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply, smul_eq_mul, fderiv_detσ X _ (hu _),
    dlogContinuousLinearMap_apply, Setup.dlog, Complex.re_sum, Setup.detProduct₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← det_real X hy σ, Complex.re_ofReal_mul, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

theorem dete_pos_of_mem_cone {y : X.H} (hy : y ∈ X.cone) : 0 < X.detProduct₂ y :=
  Finset.prod_pos fun σ _ => detσ_pos X hy σ

def PrimitiveFromZero (ρ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, ρ t

theorem hasDerivAt_Rp {ρ : ℝ → ℝ} (hρ : Continuous ρ) (s : ℝ) : HasDerivAt (PrimitiveFromZero ρ) (ρ s) s :=
  (hρ.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem contDiff_Rp {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (PrimitiveFromZero ρ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_Rp hρ.continuous s).differentiableAt, ?_⟩
  have : deriv (PrimitiveFromZero ρ) = ρ := funext fun s => (hasDerivAt_Rp hρ.continuous s).deriv
  rw [this]
  exact hρ

def DlogDetPrimitive (ρ : ℝ → ℝ) (a : FiniteAdelicGeneralLinear₂ K N) (y : X.H) : ℂ := (PrimitiveFromZero ρ (Real.log (X.detProduct₂ y * Setup.adet a)) : ℂ)

theorem hasFDerivAt_dlogDetPrimitive {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone) :
    HasFDerivAt (DlogDetPrimitive X ρ a) ((ρ (Real.log (X.detProduct₂ y * Setup.adet a)) : ℂ) • dlogContinuousLinearMap X y) y := by
  have hc := adelicDet_pos₂ a
  have h0 : X.detProduct₂ y * Setup.adet a ≠ 0 := (mul_pos (dete_pos_of_mem_cone X hy) hc).ne'
  have h1 := (hasFDerivAt_dete_dlog X hy).mul_const (Setup.adet a)
  have h2 := (Real.hasDerivAt_log h0).comp_hasFDerivAt y h1
  have h3 := (hasDerivAt_Rp hρ _).comp_hasFDerivAt y h2
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp y h3
  refine h4.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply, dlogContinuousLinearMap_apply]
  have hd : X.detProduct₂ y ≠ 0 := (dete_pos_of_mem_cone X hy).ne'
  conv_rhs => rw [← dlog_real X y h]
  push_cast
  field_simp

theorem contDiffAt_Fa {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (a : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone) :
    ContDiffAt ℝ ∞ (DlogDetPrimitive X ρ a) y := by
  have h0 : X.detProduct₂ y * Setup.adet a ≠ 0 := (mul_pos (dete_pos_of_mem_cone X hy) (adelicDet_pos₂ a)).ne'
  have h1 : ContDiffAt ℝ ∞ (fun y => X.detProduct₂ y * Setup.adet a) y := ((contDiff_coneDet X).mul contDiff_const).contDiffAt
  have h2 := (Real.contDiffAt_log.2 h0).comp y h1
  have h3 := (contDiff_Rp hρ).contDiffAt.comp y h2
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp y h3

def om1 (ρ : ℝ → ℝ) (a : FiniteAdelicGeneralLinear₂ K N) : X.H → X.H [⋀^Fin 1]→L[ℝ] ℂ :=
  extDeriv fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ X.H (Fin 0) (DlogDetPrimitive X ρ a y)

theorem weightedDlogForm_eq (ρ : ℝ → ℝ) (a : FiniteAdelicGeneralLinear₂ K N) (y : X.H) :
    om1 X ρ a y = ContinuousAlternatingMap.ofSubsingleton ℝ X.H ℂ (0 : Fin 1) (fderiv ℝ (DlogDetPrimitive X ρ a) y) := by
  rw [om1, extDeriv_constOfIsEmpty]

theorem weightedDlogForm_apply {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone) (v : Fin 1 → X.H) :
    om1 X ρ a y v = (ρ (Real.log (X.detProduct₂ y * Setup.adet a)) : ℂ) * X.dlog y (v 0) := by
  rw [weightedDlogForm_eq, ContinuousAlternatingMap.ofSubsingleton_apply_apply, (hasFDerivAt_dlogDetPrimitive X hρ a hy).fderiv]
  rfl

theorem weightedDlogForm_closed {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (a : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone) :
    extDeriv (om1 X ρ a) y = 0 := by
  refine extDeriv_extDeriv_apply (r := ∞) ?_ (by simp only [minSmoothness_of_isRCLikeNormedField]; first | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤) | norm_num | decide)
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ X.H ℂ (Fin 0)).contDiff.contDiffAt.comp y (contDiffAt_Fa X hρ a hy)

theorem weightedDlogForm_contDiffOn {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (a : FiniteAdelicGeneralLinear₂ K N) : ContDiffOn ℝ ∞ (om1 X ρ a) X.cone := by
  have hF : ContDiffOn ℝ ∞ (DlogDetPrimitive X ρ a) X.cone := fun y hy => (contDiffAt_Fa X hρ a hy).contDiffWithinAt
  have := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X.H) (F := ℂ) (0 : Fin 1)).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen (m := ∞) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (by simp))
  refine this.congr fun y _ => ?_
  rw [weightedDlogForm_eq]
  rfl

end
end ArtinGaloisProofs.SlabStokes
