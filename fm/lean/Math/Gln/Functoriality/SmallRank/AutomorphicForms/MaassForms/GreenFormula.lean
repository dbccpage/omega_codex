import Gln.Functoriality.SmallRank.Statements.MaassForms.RealPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianInvariance
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
set_option synthInstance.maxHeartbeats 80000
section
open UpperHalfPlane Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace MaassForm
structure IsComplexTestFunction (η : ℂ → ℂ) : Prop where
  sm : ContDiff ℝ ∞ η
  cs : HasCompactSupport η
  sub : tsupport η ⊆ {w | 0 < w.im}
theorem IsComplexTestFunction.d {η : ℂ → ℂ} (h : IsComplexTestFunction η) (v : ℂ) : IsComplexTestFunction fun w => fderiv ℝ η w v :=
  ⟨(h.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.cs.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans h.sub⟩
theorem IsComplexTestFunction.int {η a : ℂ → ℂ} (h : IsComplexTestFunction η) (ha : ContinuousOn a {w | 0 < w.im}) :
    Integrable fun w => a w * η w := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).1 ?_
  · exact (Function.support_mul_subset_right _ _).trans (subset_tsupport η)
  · exact ((ha.mono h.sub).mul h.sm.continuous.continuousOn).integrableOn_compact h.cs
theorem IsComplexTestFunction.congr {η a b : ℂ → ℂ} (h : IsComplexTestFunction η) (e : ∀ w : ℂ, 0 < w.im → a w = b w) :
    (fun w => a w * η w) = fun w => b w * η w := by
  ext w
  by_cases h0 : η w = 0
  · simp [h0]
  · rw [e w (h.sub (subset_tsupport η h0))]
theorem ibp {f : ℍ → ℂ} {η : ℂ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) (h : IsComplexTestFunction η) (v : ℂ) :
    ∫ w, f (ofComplex w) * fderiv ℝ η w v = -∫ w, dd v f (ofComplex w) * η w := by
  have e := h.congr fun w hw => dd_comp_ofComplex_eq_fderiv hf v hw
  refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f ∘ ofComplex) ?_
    ((h.d v).int hf.continuousOn) (h.int hf.continuousOn)
    (fun w hw => (hf.at (h.sub hw)).differentiableAt (by simp))
    fun w _ => h.sm.differentiable (by simp) w).trans ?_
  · rw [← e]; exact h.int (hf.dd v).continuousOn
  · rw [← e]; rfl
theorem IsComplexTestFunction.lap {η : ℂ → ℂ} (h : IsComplexTestFunction η) (w : ℂ) : Laplacian.laplacian η w =
    fderiv ℝ (fun w => fderiv ℝ η w 1) w 1 + fderiv ℝ (fun w => fderiv ℝ η w Complex.I) w Complex.I := by
  have d : DifferentiableAt ℝ (fderiv ℝ η) w :=
    (h.sm.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, fderiv_clm_apply d (differentiableAt_const _)]
theorem IsComplexTestFunction.lap_int {η : ℂ → ℂ} (h : IsComplexTestFunction η) : Integrable (Laplacian.laplacian η) := by
  have i (v : ℂ) := ((h.d v).d v).int (a := fun _ => 1) continuousOn_const
  simp only [one_mul] at i
  exact ((i 1).add (i Complex.I)).congr (.of_forall fun w => (h.lap w).symm)
theorem IsComplexTestFunction.div_int {η : ℂ → ℂ} (h : IsComplexTestFunction η) : Integrable fun w => η w / (w.im : ℂ) ^ 2 := by
  have := h.int (a := fun w => ((w.im : ℂ) ^ 2)⁻¹) (ContinuousOn.inv₀ (by fun_prop)
    fun w hw => pow_ne_zero 2 (by exact_mod_cast ne_of_gt hw))
  simpa only [div_eq_inv_mul] using this
theorem weakEig {f : ℍ → ℂ} {lam : ℂ} (hf : IsSmoothOnUpperHalfPlane f) (e : ∀ z, hyperbolicLaplacian f z = lam * f z) : WeakEig lam f := by
  intro η a b c
  have h : IsComplexTestFunction η := ⟨a, b, c⟩
  have i (v : ℂ) : Integrable fun w => f (ofComplex w) * fderiv ℝ (fun w => fderiv ℝ η w v) w v :=
    ((h.d v).d v).int hf.continuousOn
  have j (v : ℂ) : Integrable fun w => dd v (dd v f) (ofComplex w) * η w :=
    h.int ((hf.dd v).dd v).continuousOn
  simp only [h.lap, mul_add]
  rw [integral_add (i _) (i _), ibp hf (h.d _), ibp hf (h.d _), ibp (hf.dd _) h, ibp (hf.dd _) h,
    neg_neg, neg_neg, ← integral_add (j _) (j _), ← integral_neg, ← integral_const_mul]
  congr 1
  ext w
  by_cases h0 : η w = 0
  · simp [h0]
  have hw : 0 < w.im := c (subset_tsupport η h0)
  have := e (ofComplex w)
  rw [hyperbolicLaplacian, ← coe_im, coe_ofComplex_of_im_pos hw] at this
  have n : (w.im : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  linear_combination this
theorem measurable_ofComplex : Measurable (ofComplex : ℂ → ℍ) := by
  classical
  have c : ContinuousOn (ofComplex : ℂ → ℍ) {w | 0 < w.im} := fun w hw =>
    (contMDiffAt_ofComplex (n := 0) hw).continuousAt.continuousWithinAt
  have := c.measurable_piecewise (continuousOn_const (c := ofComplex 0)) isOpenU.measurableSet
  convert this using 1
  ext1 w
  by_cases hw : 0 < w.im
  · rw [Set.piecewise_eq_of_mem _ _ _ (by exact hw)]
  · rw [Set.piecewise_eq_of_notMem _ _ _ (by exact hw), ofComplex_apply_of_im_nonpos (not_lt.1 hw),
      ofComplex_apply_of_im_nonpos (by simp)]
end MaassForm
end
end
section
open NumberField UpperHalfPlane Matrix MeasureTheory Filter
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
def upR (h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) (RR F S0) :=
  fun i j => (fun _ => h i j, (1 : Matrix (Fin 2) (Fin 2) _) i j)
theorem realPlaceMatrix_mul (h k : SL(2, ℝ)) : (upR (h * k) : Matrix _ _ (RR F S0)) = upR h * upR k := by
  refine Matrix.ext fun i j => Prod.ext ?_ ?_
  · ext w; simp [upR, mul_apply]
  · fin_cases i <;> fin_cases j <;> simp [upR, mul_apply]
theorem realPlaceMatrix_one : (upR 1 : Matrix _ _ (RR F S0)) = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [upR] <;> rfl
variable (F S0) in
def realPlaceLift₂ (h : SL(2, ℝ)) : AdelicGL2NormOne F S0 :=
  ⟨(⟨upR h, upR h⁻¹, by rw [← realPlaceMatrix_mul, mul_inv_cancel, realPlaceMatrix_one],
    by rw [← realPlaceMatrix_mul, inv_mul_cancel, realPlaceMatrix_one]⟩, 1), mem_normOneAdelicGL_iff.2 (by
      have d : (upR h : Matrix _ _ (RR F S0)).det = 1 := by
        have := h.det_coe
        rw [det_fin_two] at this ⊢
        refine Prod.ext (funext fun w => this) ?_
        simp [upR]
      simp [abDet, d, semilocalAbs_one, finiteAdelicAbs_one])⟩
theorem isRealPlaceLift_realPlaceLift (h : SL(2, ℝ)) : IsRealPlaceLift h (realPlaceLift₂ F S0 h) := ⟨rfl, fun _ _ => rfl⟩
theorem continuous_realPlaceMatrix_apply (i j) : Continuous fun h : SL(2, ℝ) => (upR h : Matrix _ _ (RR F S0)) i j :=
  (continuous_pi fun _ => continuous_subtype_val.matrix_elem i j).prodMk continuous_const
theorem continuous_realPlaceLift : Continuous (realPlaceLift₂ F S0) :=
  Continuous.subtype_mk ((cont_gl continuous_realPlaceMatrix_apply fun i j => (continuous_realPlaceMatrix_apply i j).comp continuous_inv).prodMk
    continuous_const) _
theorem right_of_vol {m : GeneralLinearMeasureData F S0 (Fin 2)} (hv : m.μ m.D < ⊤) : m.μ.IsMulRightInvariant := by
  have := m.haar
  refine ⟨fun y => ?_⟩
  have := Measure.isHaarMeasure_map_mul_right m.μ y
  have fd : IsFundamentalDomain ((ΓL F S0 _).subgroupOf (AdelicGL2NormOne F S0)) ((· * y) ⁻¹' m.D) m.μ :=
    IsFundamentalDomain.preimage_of_equiv m.fd (quasiMeasurePreserving_mul_right m.μ y)
      Function.bijective_id fun γ g => mul_assoc _ _ _
  refine haar_unique _ _ (B := m.D) ?_ ?_ ?_
  · exact ((Homeomorph.mulRight y).measurableEmbedding.map_apply m.μ m.D).trans
      (fd.measure_eq m.fd)
  · exact IsFundamentalDomain.measure_ne_zero (NeZero.ne _) m.fd
  · exact hv.ne
theorem fd_right {m : GeneralLinearMeasureData F S0 (Fin 2)} (hr : m.μ.IsMulRightInvariant) {a : AdelicGL2NormOne F S0 → ℂ}
    (ha : ∀ γ ∈ (ΓL F S0 _).subgroupOf (AdelicGL2NormOne F S0), ∀ g, a (γ * g) = a g) (y : AdelicGL2NormOne F S0) :
    ∫ g in m.D, a (g * y) ∂m.μ = ∫ g in m.D, a g ∂m.μ := by
  have := m.haar
  have mp := measurePreserving_mul_right m.μ y
  have fd : IsFundamentalDomain ((ΓL F S0 _).subgroupOf (AdelicGL2NormOne F S0)) ((· * y) '' m.D) m.μ :=
    IsFundamentalDomain.image_of_equiv m.fd (Equiv.mulRight y)
      (measurePreserving_mul_right m.μ y⁻¹).quasiMeasurePreserving (Equiv.refl _)
      fun γ g => mul_assoc _ _ _
  rw [IsFundamentalDomain.setIntegral_eq m.fd fd (f := a) fun γ g => ha γ.1 γ.2 g,
    mp.setIntegral_image_emb (Homeomorph.mulRight y).measurableEmbedding]

theorem exists_hilbertCompletionVector_weightZero (V : GL2QuotientFiniteVolume F S0) {ρ : CuspFin F S0 (Fin 2)} {φ : AdelicGL2NormOne F S0 → ℂ} {lam : ℂ}
    (hb : IsBoundedCuspFormGL2 φ) (h0 : IsWeightZeroEigenfunction lam φ)
    (hn : ∃ ψ ∈ ρ.ρ, ∫ g in ρ.m.D, φ g * starRingEnd ℂ (ψ g) ∂ρ.m.μ ≠ 0) :
    ∃ x : HilbertCompletionVector ρ, x.Λ ≠ 0 ∧ x.IsWeightZeroVector lam := by
  obtain ⟨hc, ⟨M, hM⟩, hl, -⟩ := hb
  obtain ⟨ψ₀, hψ₀, hne⟩ := hn
  have hv := V ρ.m
  have hr := right_of_vol hv
  have := ρ.m.haar
  set ν := ρ.m.μ.restrict ρ.m.D with hν
  have : IsFiniteMeasure ν := ⟨by simpa [hν] using hv⟩
  have C (ψ : ρ.ρ) := ρ.cusp.1.1 ψ.2
  have iψ (ψ : ρ.ρ) : Integrable (fun g => starRingEnd ℂ (ψ.1 g)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((C ψ).2.2.1.integrable one_le_two)
  have i (ψ : ρ.ρ) (y) : Integrable (fun g => φ (g * y) * starRingEnd ℂ (ψ.1 g)) ν :=
    (iψ ψ).bdd_mul (c := M) (hc.comp (continuous_mul_const y)).aestronglyMeasurable (.of_forall fun _ => hM _)
  have i1 (ψ : ρ.ρ) : Integrable (fun g => φ g * starRingEnd ℂ (ψ.1 g)) ν := by simpa using i ψ 1
  let Λ : ρ.ρ →ₗ⋆[ℂ] ℂ :=
    { toFun := fun ψ => ∫ g, φ g * starRingEnd ℂ (ψ.1 g) ∂ν
      map_add' := fun a b => by
        rw [← integral_add (i1 a) (i1 b)]; simp [mul_add]
      map_smul' := fun c a => by
        rw [smul_eq_mul, ← integral_const_mul]; congr 1; ext g; simp; ring }
  have φ2 : MemLp φ 2 ν := MemLp.of_bound hc.aestronglyMeasurable M (.of_forall hM)
  have bd : ∃ C : NNReal, ∀ ψ : ρ.ρ, ‖Λ ψ‖ₑ ≤ C * eLpNorm ψ.1 2 ν := by
    refine ⟨(eLpNorm φ 2 ν).toNNReal, fun ψ => ?_⟩
    rw [ENNReal.coe_toNNReal φ2.eLpNorm_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_enorm_le_eLpNorm_one.trans ?_
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
      (fun a b => a * starRingEnd ℂ b) 1 (continuous_fst.mul (Complex.continuous_conj.comp continuous_snd))
      φ2.aestronglyMeasurable (C ψ).2.2.1.aestronglyMeasurable (.of_forall fun _ => by simp)
    simpa using this
  refine ⟨⟨Λ, bd⟩, fun e => hne (LinearMap.congr_fun e ⟨ψ₀, hψ₀⟩), fun ψ => ?_⟩
  choose f sm eig val using h0
  let y : ℍ → AdelicGL2NormOne F S0 := fun z => realPlaceLift₂ _ _ z.toSL2R
  have yc : Continuous y := continuous_realPlaceLift.comp continuous_toSL2R
  have fy (g z) : φ (g * y z) = f g z := by rw [val g _ _ (isRealPlaceLift_realPlaceLift _), toSL2R_smul_I]
  refine ⟨fun z => ∫ g, φ (g * y z) * starRingEnd ℂ (ψ.1 g) ∂ν, ?_, ?_, fun h y' hy => ?_⟩
  · refine continuous_of_dominated (bound := fun g => M * ‖starRingEnd ℂ (ψ.1 g)‖) (fun z => (i ψ _).1)
      (fun z => .of_forall fun g => ?_) ((iψ ψ).norm.const_mul M) 
      (.of_forall fun g => (hc.comp ((continuous_const_mul g).comp yc)).mul continuous_const)
    rw [norm_mul]; gcongr; exact hM _
  · have fub (θ : ℂ → ℂ) (hθ : Integrable θ) :
        ∫ w, (∫ g, φ (g * y (ofComplex w)) * starRingEnd ℂ (ψ.1 g) ∂ν) * θ w =
        ∫ g, (∫ w, f g (ofComplex w) * θ w) * starRingEnd ℂ (ψ.1 g) ∂ν := by
      have m : Measurable fun p : ℂ × AdelicGL2NormOne F S0 => φ (p.2 * y (ofComplex p.1)) :=
        hc.measurable.comp (measurable_snd.mul (yc.measurable.comp (measurable_ofComplex.comp measurable_fst)))
      have := (hθ.mul_prod (iψ ψ)).bdd_mul (c := M) m.aestronglyMeasurable (.of_forall fun _ => hM _)
      have s := integral_integral_swap (f := fun (w : ℂ) g =>
        φ (g * y (ofComplex w)) * (θ w * starRingEnd ℂ (ψ.1 g))) this
      simp only [← integral_mul_const, ← fy]
      simp only [← mul_assoc] at s
      refine Eq.trans ?_ s
      simp only [mul_right_comm _ (θ _)]
    intro η a b c
    rw [fub _ (IsComplexTestFunction.lap_int ⟨a, b, c⟩), fub _ (IsComplexTestFunction.div_int ⟨a, b, c⟩), ← integral_neg,
      ← integral_const_mul]
    congr 1; ext g
    rw [← neg_mul, weakEig (sm g) (eig g) η a b c, mul_assoc]
  · have := fd_right hr (a := fun g => φ g * starRingEnd ℂ (ψ.1 (g * y'⁻¹)))
      (fun γ hγ g => by rw [hl γ hγ, mul_assoc, (C ψ).2.1 γ hγ]) y'
    simp only [mul_inv_cancel_right] at this
    refine this.symm.trans ?_
    simp only [fy, val _ _ _ hy, hν]
theorem realDictionaryOfVector_holds : RealDictionaryOfVector := fun _ _ V R v₀ ρ _ lam w hb h0 hn =>
  let ⟨x, h1, h2⟩ := exists_hilbertCompletionVector_weightZero (V v₀) hb h0 hn
  R v₀ ρ x lam w h1 h2
end MaassForm
end
end
