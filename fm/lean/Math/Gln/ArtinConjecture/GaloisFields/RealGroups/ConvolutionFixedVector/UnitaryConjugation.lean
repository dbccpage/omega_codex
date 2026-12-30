import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.CentralConvolution
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.QRDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.UnitaryFrobeniusReciprocity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev InvertibleMatrices (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) := {g | IsUnit g.det}

def UnitaryConjugationCoordMap (k : Matrix (Fin N) (Fin N) ℂ) : (Fin N → Fin N → ℂ) →ₗ[ℝ] (Fin N → Fin N → ℂ) where
  toFun x := fun i j => (k * Matrix.of x * star k) i j
  map_add' x y := by
    funext i j
    show (k * (Matrix.of x + Matrix.of y) * star k) i j = (k * Matrix.of x * star k) i j + (k * Matrix.of y * star k) i j
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' r x := by
    funext i j
    show (k * (r • Matrix.of x) * star k) i j = r • (k * Matrix.of x * star k) i j
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem of_Cj_eq_mul_mul_star (k : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → Fin N → ℂ) :
    Matrix.of (UnitaryConjugationCoordMap k x) = k * Matrix.of x * star k := rfl

def Q (x : Fin N → Fin N → ℂ) : ℝ := ∑ i, ∑ j, ‖x j i‖ ^ 2

theorem Q_trace (x : Fin N → Fin N → ℂ) : Q x = ((Matrix.of x)ᴴ * Matrix.of x).trace.re := by
  simp only [Q, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem quadraticForm_unitaryConj (k : Matrix (Fin N) (Fin N) ℂ) (hk : k ∈ Matrix.unitaryGroup (Fin N) ℂ) (x : Fin N → Fin N → ℂ) :
    Q (UnitaryConjugationCoordMap k x) = Q x := by
  have h1 : kᴴ * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk
  rw [Q_trace, Q_trace, of_Cj_eq_mul_mul_star, Matrix.star_eq_conjTranspose]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [show k * ((Matrix.of x)ᴴ * kᴴ) * (k * Matrix.of x * kᴴ)
      = k * ((Matrix.of x)ᴴ * (kᴴ * k) * Matrix.of x) * kᴴ by simp only [Matrix.mul_assoc]]
  rw [h1, Matrix.mul_one, Matrix.trace_mul_cycle, h1, Matrix.one_mul]

theorem integral_comp_unitaryConj (k : Matrix (Fin N) (Fin N) ℂ) (hk : k ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (φ : (Fin N → Fin N → ℂ) → ℂ) : ∫ x, φ (UnitaryConjugationCoordMap k x) = ∫ x, φ x := by
  have h1 : k * star k = 1 := Matrix.mem_unitaryGroup_iff.1 hk
  have h2 : star k * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk
  have inv : ∀ a : Matrix (Fin N) (Fin N) ℂ, star a * a = 1 → ∀ x, UnitaryConjugationCoordMap (star a) (UnitaryConjugationCoordMap a x) = x := by
    intro a ha x
    refine Matrix.of.injective ?_
    rw [of_Cj_eq_mul_mul_star, of_Cj_eq_mul_mul_star, star_star, show star a * (a * Matrix.of x * star a) * a
      = (star a * a) * Matrix.of x * (star a * a) by simp only [Matrix.mul_assoc], ha, Matrix.one_mul, Matrix.mul_one]
  have e1 : UnitaryConjugationCoordMap k ∘ₗ UnitaryConjugationCoordMap (star k) = LinearMap.id := LinearMap.ext fun x => by
    simpa using inv (star k) (by rw [star_star]; exact h1) x
  have e2 : UnitaryConjugationCoordMap (star k) ∘ₗ UnitaryConjugationCoordMap k = LinearMap.id := LinearMap.ext fun x => inv k h2 x
  have hd : LinearMap.det (UnitaryConjugationCoordMap k) ≠ 0 := by
    intro h0
    have := congrArg LinearMap.det e1
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
    exact zero_ne_one this
  have me : MeasurableEmbedding (UnitaryConjugationCoordMap k) :=
    (LinearEquiv.ofLinearMap (UnitaryConjugationCoordMap k) (UnitaryConjugationCoordMap (star k)) e1 e2).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have : (volume : Measure (Fin N → Fin N → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin N → Fin N → ℂ)) hd
  have hQ : Continuous (Q (N := N)) := by unfold Q; fun_prop
  have hopen : IsOpen {x : Fin N → Fin N → ℂ | Q x < 1} := isOpen_lt hQ continuous_const
  have hpre : (UnitaryConjugationCoordMap k) ⁻¹' {x | Q x < 1} = {x | Q x < 1} := by ext x; simp [quadraticForm_unitaryConj k hk x]
  have hpos : (volume : Measure (Fin N → Fin N → ℂ)) {x | Q x < 1} ≠ 0 :=
    (hopen.measure_pos volume ⟨0, by simp [Q]⟩).ne'
  have hfin : (volume : Measure (Fin N → Fin N → ℂ)) {x | Q x < 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (isCompact_closedBall (0 : Fin N → Fin N → ℂ) 1).measure_lt_top.ne
      (measure_mono fun x (hx : Q x < 1) => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hij : ‖x i j‖ ^ 2 ≤ Q x :=
      (Finset.single_le_sum (f := fun a => ‖x a j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun b => ∑ a, ‖x a b‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    nlinarith [norm_nonneg (x i j)]
  have hc := congrArg (fun m : Measure (Fin N → Fin N → ℂ) => m {x | Q x < 1}) hmap
  simp only [Measure.smul_apply, smul_eq_mul, me.map_apply, hpre] at hc
  have hone : ENNReal.ofReal |(LinearMap.det (UnitaryConjugationCoordMap k))⁻¹| = 1 := by
    refine (ENNReal.mul_left_inj hpos hfin).1 ?_
    rw [one_mul]; exact hc.symm
  rw [← me.integral_map, hmap, hone, one_smul]

section
variable {h : Matrix (Fin N) (Fin N) ℂ → ℂ} {w : Matrix (Fin N) (Fin N) ℂ → ℂ}

theorem unit_of_ne (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) {x : Matrix (Fin N) (Fin N) ℂ} (hx : h x ≠ 0) : IsUnit x.det :=
  hh.2.2 (subset_tsupport _ hx)

theorem mul_mem {g x : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) (hx : IsUnit x.det) : IsUnit (g * x).det := by
  rw [Matrix.det_mul]; exact hg.mul hx

theorem joint_cont (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) (hw : ContinuousOn w (InvertibleMatrices N)) :
    ContinuousOn (Function.uncurry fun (g : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → Fin N → ℂ) =>
      h (Matrix.of x) * w (g * Matrix.of x)) (InvertibleMatrices N ×ˢ Set.univ) := by
  rintro ⟨g, x⟩ ⟨hg, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hof : Continuous fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N → Fin N → ℂ) => (Matrix.of p.2) := continuous_snd
  by_cases hx : Matrix.of x ∈ tsupport h
  · have hopen : IsOpen (InvertibleMatrices N) := by
      have : InvertibleMatrices N = (fun g : Matrix (Fin N) (Fin N) ℂ => g.det) ⁻¹' {z | z ≠ 0} := by
        ext a; simp [isUnit_iff_ne_zero]
      rw [this]
      exact isOpen_ne.preimage continuous_id.matrix_det
    have h1 : ContinuousAt w (g * Matrix.of x) :=
      hw.continuousAt (hopen.mem_nhds (mul_mem hg (hh.2.2 hx)))
    refine ((hh.1.continuous.comp hof).continuousAt).mul ?_
    exact h1.comp (f := fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N → Fin N → ℂ) => p.1 * Matrix.of p.2) (x := (g, x))
      (Continuous.matrix_mul continuous_fst hof).continuousAt
  · have he : ∀ᶠ p in 𝓝 (g, x), h (Matrix.of p.2) = 0 :=
      hof.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hx)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [he] with p hp
    simp [Function.uncurry, hp]

theorem cpt (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) : IsCompact {x : Fin N → Fin N → ℂ | Matrix.of x ∈ tsupport h} := hh.2.1

theorem continuousOn_rightConvolution (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) (hw : ContinuousOn w (InvertibleMatrices N)) :
    ContinuousOn (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w) (InvertibleMatrices N) :=
  continuousOn_integral_of_compact_support (cpt hh) (joint_cont hh hw) fun g x _ hx => by
    rw [image_eq_zero_of_notMem_tsupport (f := h) (x := Matrix.of x) hx, zero_mul]

theorem integrable_rc (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) (hw : ContinuousOn w (InvertibleMatrices N))
    {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) :
    Integrable fun x : Fin N → Fin N → ℂ => h (Matrix.of x) * w (g * Matrix.of x) := by
  have hc : Continuous fun x : Fin N → Fin N → ℂ => h (Matrix.of x) * w (g * Matrix.of x) :=
    (joint_cont hh hw).comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hg, trivial⟩
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (cpt hh) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (f := h) (x := Matrix.of x) hx, zero_mul])

theorem rightConvolution_add (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) {w' : Matrix (Fin N) (Fin N) ℂ → ℂ} (hw : ContinuousOn w (InvertibleMatrices N))
    (hw' : ContinuousOn w' (InvertibleMatrices N)) {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) :
    ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (w + w') g = ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w g + ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w' g := by
  unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction
  rw [← integral_add (integrable_rc hh hw hg) (integrable_rc hh hw' hg)]
  simp [mul_add]

theorem rightConvolution_smul (c : ℂ) (g : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (c • w) g = c * ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w g := by
  unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction
  rw [← integral_const_mul]
  simp [mul_left_comm]

theorem rightConvolution_congr (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) {w' : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (he : ∀ y, IsUnit y.det → w y = w' y) {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) :
    ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w g = ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w' g := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : h (Matrix.of x) = 0
  · simp [hx]
  · simp [he _ (mul_mem hg (unit_of_ne hh hx))]

theorem principalSeries_rightConvolution (hh : ArtinGalois.EllipticWhittakerLocal.TestGL h) {l : Fin N → ℤ} (hp : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l w) :
    ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w) := by
  intro b g hb hbu hgu
  unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : h (Matrix.of x) = 0
  · simp [hx]
  · simp only []
    rw [Matrix.mul_assoc, hp b _ hb hbu (mul_mem hgu (unit_of_ne hh hx))]
    ring

theorem rightConvolution_comm_unitary_translate (hK : ArtinGalois.EllipticWhittakerLocal.IsUnitaryConjInvariant h) {k : Matrix (Fin N) (Fin N) ℂ}
    (hk : k ∈ Matrix.unitaryGroup (Fin N) ℂ) (g : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w (g * k) = ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (fun y => w (y * k)) g := by
  unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction
  conv_rhs => rw [← integral_comp_unitaryConj k hk]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : star k * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk
  simp only [of_Cj_eq_mul_mul_star, hK k hk]
  rw [Matrix.mul_assoc g (k * Matrix.of x * star k) k, Matrix.mul_assoc (k * Matrix.of x) (star k) k, h2,
    Matrix.mul_one, ← Matrix.mul_assoc]

end

theorem iwasawa (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g.det) :
    ∃ b k : Matrix (Fin N) (Fin N) ℂ, b.BlockTriangular id ∧ IsUnit b.det ∧
      k ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ g = b * k := by
  obtain ⟨k, b, e, hb, hk, -⟩ := ArtinGaloisProofs.z6pol.qr g⁻¹
  have hd : IsUnit b.det := by
    have := Matrix.isUnit_nonsing_inv_det g hg
    rw [e, Matrix.det_mul] at this
    exact (IsUnit.mul_iff.1 this).2
  have : Invertible b := Matrix.invertibleOfIsUnitDet b hd
  refine ⟨b⁻¹, kᴴ, Matrix.blockTriangular_inv_of_blockTriangular hb, Matrix.isUnit_nonsing_inv_det b hd, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hk
  · rw [← Matrix.nonsing_inv_nonsing_inv g hg, e, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hk]

theorem one_unit : IsUnit (1 : Matrix (Fin N) (Fin N) ℂ).det := by simp

theorem unitary_unit {k : Matrix (Fin N) (Fin N) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin N) ℂ) : IsUnit k.det :=
  Matrix.isUnit_det_of_right_inverse (Matrix.mem_unitaryGroup_iff.1 hk)

end ArtinGaloisProofs.UnitaryFrobeniusReciprocity
