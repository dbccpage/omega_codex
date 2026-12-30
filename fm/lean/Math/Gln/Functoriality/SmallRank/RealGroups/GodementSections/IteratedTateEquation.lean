import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.ForMathlib.Compatibility.MemLp
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def lM (b : UpperTriangularIndex n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := fun a c => uM b (Fin.rev a) (Fin.rev c)
def dU (b : UpperTriangularIndex n → 𝕜) (a : Fin n) : 𝕜 := b ⟨(a, a), le_rfl⟩
def MatrixFourierSchwartz₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n m : ℕ) (b : Bool) (Θ : SchwartzMatrixSpace 𝕜 n m), ∃ Θ' : SchwartzMatrixSpace 𝕜 n m, ⇑Θ' = matrixFourierTransform b Θ
def IsPolynomiallyTemperedWeight (W : (UpperTriangularIndex n → 𝕜) → ℂ) : Prop := ∃ M : ℕ, Integrable fun b : UpperTriangularIndex n → 𝕜 => ((1 + ‖b‖) ^ M)⁻¹ * ‖W b‖
def IteratedTateEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (i : Fin n → C.I) (v : Fin n → ℂ),
  (∀ a, 0 < (v a).re ∧ (v a).re < 1) →
  IsPolynomiallyTemperedWeight (fun b : UpperTriangularIndex n → 𝕜 => ∏ a, (C.ch (i a) (v a) (dU b a))⁻¹) ∧
  IsPolynomiallyTemperedWeight (fun b : UpperTriangularIndex n → 𝕜 => ∏ a, C.ch (i a) (v a - 1) (dU b (Fin.rev a))) ∧
  ∀ Ξ : SchwartzMatrixSpace 𝕜 n n,
    ∫ b : UpperTriangularIndex n → 𝕜, matrixFourierTransform true Ξ (uM b) * ∏ a, (C.ch (i a) (v a) (dU b a))⁻¹ =
      (∏ a, C.gam (i a) (v a)) * ∫ b : UpperTriangularIndex n → 𝕜, Ξ (lM b) * ∏ a, C.ch (i a) (v a - 1) (dU b (Fin.rev a))
def Red : Prop := IwasawaMeasureFormula → MatrixFourierSchwartz₂ → IteratedTateEquation → GodementJacquetStripSections
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
theorem dkp : (0 : ℝ) < dk 𝕜 := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := 𝕜)
theorem dk_sq_eq_pow_dk : ((dk 𝕜 : ℝ)) ^ 2 = (dk 𝕜 : ℝ) ^ dk 𝕜 := by
  have h1 : 0 < dk 𝕜 := Module.finrank_pos
  have h2 : dk 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜
  interval_cases h : dk 𝕜 <;> norm_num
theorem inner_eq (x y : 𝕜) : (⟪x, y⟫_ℝ : ℝ) = RCLike.re (x * conj y) := by
  change RCLike.re (inner 𝕜 x y) = _
  rw [RCLike.inner_apply, ← RCLike.conj_re]
  simp [mul_comm]
def sg (b : Bool) : ℝ := if b then -1 else 1
theorem ps_eq (b : Bool) (x : 𝕜) : ps b x = Complex.exp (((-2 * π * (sg b * dk 𝕜 * RCLike.re x) : ℝ) : ℂ) * Complex.I) := by
  unfold ps sg
  congr 1
  cases b <;> simp <;> ring
theorem norm_ps (b : Bool) (x : 𝕜) : ‖ps b x‖ = 1 := by
  rw [ps_eq, Complex.norm_exp_ofReal_mul_I]
theorem ps_cont (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by
  have : (ps b : 𝕜 → ℂ) = fun x => Complex.exp (((-2 * π * (sg b * dk 𝕜 * RCLike.re x) : ℝ) : ℂ) * Complex.I) := funext (ps_eq b)
  rw [this]
  have : Continuous (RCLike.re : 𝕜 → ℝ) := RCLike.continuous_re
  fun_prop
theorem ps_add (b : Bool) (x y : 𝕜) : ps b (x + y) = ps b x * ps b y := by
  rw [ps_eq, ps_eq, ps_eq, ← Complex.exp_add]
  congr 1
  rw [map_add]; push_cast; ring
def cr (r : ℝ) (z : 𝕜) : 𝕜 := (r : 𝕜) * conj z
def cL (r : ℝ) (h : r ≠ 0) : 𝕜 ≃L[ℝ] 𝕜 :=
  (RCLike.conjCLE (K := 𝕜)).trans (LinearEquiv.smulOfNeZero ℝ 𝕜 r h).toContinuousLinearEquiv
theorem cL_ap (r : ℝ) (h : r ≠ 0) (z : 𝕜) : cL r h z = cr r z := by
  simp [cL, cr, RCLike.real_smul_eq_coe_mul]
theorem cr_cr_eq_mul (r r' : ℝ) (z : 𝕜) : cr r (cr r' z) = ((r * r' : ℝ) : 𝕜) * z := by
  simp [cr, mul_assoc]
theorem integral_comp_conj_smul (r : ℝ) (h : r ≠ 0) (g : 𝕜 → ℂ) : ∫ y, g (cr r y) = ((|r| ^ dk 𝕜 : ℝ)⁻¹ : ℝ) * ∫ z, g z := by
  have h1 := Measure.integral_comp_smul (volume : Measure 𝕜) (fun z => g (conj z)) r
  have h2 : ∫ z : 𝕜, g (conj z) = ∫ z, g z :=
    (RCLike.conjLIE (K := 𝕜)).measurePreserving.integral_comp' (f := (RCLike.conjLIE (K := 𝕜)).toMeasurableEquiv) g
  have h3 : ∀ y : 𝕜, g (conj (r • y)) = g (cr r y) := fun y => by simp [cr, RCLike.real_smul_eq_coe_mul]
  simp only [h3] at h1
  rw [h1, h2, abs_inv, abs_pow, Complex.real_smul]
theorem integrable_comp_conj_smul (r : ℝ) (h : r ≠ 0) {g : 𝕜 → ℂ} (hg : Integrable g) : Integrable fun y => g (cr r y) := by
  have h2 : Integrable fun z : 𝕜 => g (conj z) :=
    (RCLike.conjLIE (K := 𝕜)).measurePreserving.integrable_comp_emb (RCLike.conjLIE (K := 𝕜)).toMeasurableEquiv.measurableEmbedding |>.2 hg
  have := h2.comp_smul h
  refine this.congr (ae_of_all _ fun y => ?_)
  simp [cr, RCLike.real_smul_eq_coe_mul]
def f1 (b : Bool) (f : 𝕜 → ℂ) (y : 𝕜) : ℂ := (dk 𝕜 : ℂ) * ∫ x, f x * ps b (x * y)
theorem inner_conj_smul (b : Bool) (x y : 𝕜) : (⟪x, cr (sg b * dk 𝕜) y⟫_ℝ : ℝ) = sg b * dk 𝕜 * RCLike.re (x * y) := by
  rw [inner_eq]
  simp only [cr, map_mul, RCLike.conj_ofReal, RCLike.conj_conj]
  rw [mul_left_comm, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
theorem sign_mul_degree_ne_zero (b : Bool) : sg b * dk 𝕜 ≠ 0 :=
  mul_ne_zero (by cases b <;> simp [sg]) (dkp (𝕜 := 𝕜)).ne'
theorem f1_eq (b : Bool) (f : 𝕜 → ℂ) (y : 𝕜) : f1 b f y = (dk 𝕜 : ℂ) * 𝓕 f (cr (sg b * dk 𝕜) y) := by
  rw [f1, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ps_eq, inner_conj_smul, mul_comm]
theorem exists_schwartz_eq_f1 (b : Bool) (φ : SchwartzMap 𝕜 ℂ) : ∃ φ' : SchwartzMap 𝕜 ℂ, ⇑φ' = f1 b φ := by
  refine ⟨(dk 𝕜 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (cL _ (sign_mul_degree_ne_zero (𝕜 := 𝕜) b)) (𝓕 φ), ?_⟩
  ext y
  rw [f1_eq]
  simp [cL_ap, SchwartzMap.fourier_coe]
theorem inv1 {f : 𝕜 → ℂ} (hc : Continuous f) (hi : Integrable f) (hh : Integrable (f1 true f)) :
    f1 false (f1 true f) = f := by
  have d0 : (dk 𝕜 : ℝ) ≠ 0 := dkp.ne'
  have dC : (dk 𝕜 : ℂ) ≠ 0 := by exact_mod_cast d0
  have s1 : sg true * (dk 𝕜 : ℝ) = -dk 𝕜 := by simp [sg]
  have hF : Integrable (𝓕 f) := by
    have := (integrable_comp_conj_smul (-(dk 𝕜 : ℝ)⁻¹) (by simpa using d0) hh).const_mul ((dk 𝕜 : ℂ)⁻¹)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [f1_eq, s1, cr_cr_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ dC, one_mul]
    simp [d0]
  have key := hc.fourierInv_fourier_eq hi hF
  ext x
  conv_rhs => rw [← key]
  rw [Real.fourierInv_eq', f1]
  set h : 𝕜 → ℂ := fun z => 𝓕 f z * ps false (cr (-(dk 𝕜 : ℝ)⁻¹) z * x) with hh'
  have e1 : ∀ y, f1 true f y * ps false (y * x) = (dk 𝕜 : ℂ) * h (cr (-(dk 𝕜 : ℝ)) y) := fun y => by
    have c1 : cr (-(dk 𝕜 : ℝ)⁻¹) (cr (-(dk 𝕜 : ℝ)) y) = y := by rw [cr_cr_eq_mul]; simp [d0]
    simp only [hh']
    rw [f1_eq, s1, c1, mul_assoc]
  have e2 : ∀ z, h z = Complex.exp (((2 * π * ⟪z, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f z := fun z => by
    simp only [hh', smul_eq_mul]
    rw [mul_comm, ps_eq]
    congr 2
    have : RCLike.re (cr (-(dk 𝕜 : ℝ)⁻¹) z * x) = -(dk 𝕜 : ℝ)⁻¹ * RCLike.re (conj z * x) := by
      rw [cr, mul_assoc, RCLike.re_ofReal_mul]
    rw [this, inner_eq, ← RCLike.conj_re (z * conj x)]
    simp only [map_mul, RCLike.conj_conj, sg]
    push_cast
    field_simp
  show (dk 𝕜 : ℂ) * ∫ y, f1 true f y * ps false (y * x) = _
  simp only [e1]
  rw [integral_const_mul, integral_comp_conj_smul _ (neg_ne_zero.2 d0), ← integral_congr_ae (ae_of_all _ e2), abs_neg, abs_of_pos dkp, ← dk_sq_eq_pow_dk]
  have : ((dk 𝕜 : ℂ)) * ((dk 𝕜 : ℂ) * ((((dk 𝕜 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) = 1 := by
    push_cast
    field_simp
  rw [← mul_assoc, ← mul_assoc]
  rw [← mul_assoc] at this
  rw [this, one_mul]
variable {ι : Type} [Fintype ι]
abbrev EuclideanPiSpace (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] := PiLp 2 (fun _ : ι => 𝕜)
def EuclideanPiEquiv : EuclideanPiSpace 𝕜 ι ≃L[ℝ] (ι → 𝕜) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => 𝕜)
theorem vol_T : ∃ c : ℝ, ∀ g : (ι → 𝕜) → ℂ, ∫ x, g x = c * ∫ v : EuclideanPiSpace 𝕜 ι, g (EuclideanPiEquiv v) := by
  have hT : (Measure.map (EuclideanPiEquiv (𝕜 := 𝕜) (ι := ι)) volume).IsAddHaarMeasure := (EuclideanPiEquiv (𝕜 := 𝕜) (ι := ι)).isAddHaarMeasure_map _
  have := Measure.isAddLeftInvariant_eq_smul (volume : Measure (ι → 𝕜)) (Measure.map (EuclideanPiEquiv (𝕜 := 𝕜) (ι := ι)) volume)
  refine ⟨(Measure.addHaarScalarFactor volume (Measure.map (EuclideanPiEquiv (𝕜 := 𝕜) (ι := ι)) volume) : NNReal), fun g => ?_⟩
  conv_lhs => rw [this]
  have e : ∫ x, g x ∂Measure.map (EuclideanPiEquiv (𝕜 := 𝕜) (ι := ι)) volume = ∫ v, g (EuclideanPiEquiv v) :=
    (EuclideanPiEquiv (𝕜 := 𝕜) (ι := ι)).toHomeomorph.measurableEmbedding.integral_map g
  rw [integral_smul_nnreal_measure, e, NNReal.smul_def, Complex.real_smul]
def scaledEuclideanEquiv (b : Bool) : (ι → 𝕜) ≃L[ℝ] EuclideanPiSpace 𝕜 ι :=
  (ContinuousLinearEquiv.piCongrRight fun _ : ι => cL (𝕜 := 𝕜) (sg b * dk 𝕜) (sign_mul_degree_ne_zero b)).trans EuclideanPiEquiv.symm
theorem inner_pi_conj_smul (b : Bool) (v : EuclideanPiSpace 𝕜 ι) (y : ι → 𝕜) :
    (⟪v, scaledEuclideanEquiv b y⟫_ℝ : ℝ) = sg b * dk 𝕜 * RCLike.re (EuclideanPiEquiv v ⬝ᵥ y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := inner_conj_smul b (EuclideanPiEquiv v i) (y i)
  rw [← cL_ap _ (sign_mul_degree_ne_zero b)] at this
  exact this
theorem exists_schwartz_eq_ft (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) : ∃ Φ' : SchwartzMap (ι → 𝕜) ℂ, ⇑Φ' = ft b Φ := by
  obtain ⟨c, hc⟩ := vol_T (𝕜 := 𝕜) (ι := ι)
  refine ⟨((dk 𝕜 : ℂ) ^ Fintype.card ι * c) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledEuclideanEquiv b)
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ EuclideanPiEquiv Φ)), ?_⟩
  ext y
  rw [ft, hc]
  simp only [smul_apply, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp, SchwartzMap.fourier_coe]
  rw [Real.fourier_eq', mul_assoc]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul]
  rw [ps_eq, inner_pi_conj_smul, mul_comm]
  rfl
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
section gen
variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
def Tm (μ : Measure X) (w : X → ℂ) : Prop := ∃ M : ℕ, Integrable (fun x => ((1 + ‖x‖) ^ M)⁻¹ * ‖w x‖) μ
theorem inv_one_add_norm_pow_anti {M M' : ℕ} (h : M ≤ M') (x : X) : ((1 + ‖x‖) ^ M')⁻¹ ≤ ((1 + ‖x‖) ^ M)⁻¹ := by
  have : (1 : ℝ) ≤ 1 + ‖x‖ := by simp
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this h)
theorem continuous_inv_one_add_norm_pow (M : ℕ) : Continuous fun x : X => ((1 + ‖x‖) ^ M)⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun x => by positivity
theorem Tm.mono {μ : Measure X} {w : X → ℂ} {M M' : ℕ} (mw : Measurable w) (h : M ≤ M')
    (hi : Integrable (fun x => ((1 + ‖x‖) ^ M)⁻¹ * ‖w x‖) μ) : Integrable (fun x => ((1 + ‖x‖) ^ M')⁻¹ * ‖w x‖) μ :=
  hi.mono' (((continuous_inv_one_add_norm_pow M').measurable.mul mw.norm).aestronglyMeasurable) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_one_add_norm_pow_anti h x) (norm_nonneg _))
end gen
section sch
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem schwartz_le_inv_one_add_norm_pow (φ : SchwartzMap X ℂ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ((1 + ‖x‖) ^ M)⁻¹ := by
  refine ⟨2 ^ M * ((Finset.Iic (M, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ, by positivity, fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, 0)) le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero] at this
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact this
variable [MeasurableSpace X] [BorelSpace X]
theorem integrable_schwartz_mul_tempered {μ : Measure X} {w : X → ℂ} (mw : Measurable w) (t : Tm μ w) (φ : SchwartzMap X ℂ) :
    Integrable (fun x => φ x * w x) μ := by
  obtain ⟨M, hM⟩ := t
  obtain ⟨C, c0, hC⟩ := schwartz_le_inv_one_add_norm_pow φ M
  have m : Measurable φ := φ.continuous.measurable
  refine (hM.const_mul C).mono' (m.mul mw).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
end sch
section sl
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
def s1 (Ψ : SchwartzMap (A × B) ℂ) (b : B) : SchwartzMap A ℂ :=
  SchwartzMap.compCLM ℂ (g := fun a : A => (a, b))
    (by
      have := ((ContinuousLinearMap.inl ℝ A B).hasTemperateGrowth).add (Function.HasTemperateGrowth.const ((0, b) : A × B))
      convert this using 1
      ext z <;> simp)
    ⟨1, 1, fun z => by
      have : ‖z‖ ≤ ‖((z, b) : A × B)‖ := le_max_left _ _
      simp only [pow_one, one_mul]; linarith⟩ Ψ
def s2 (Ψ : SchwartzMap (A × B) ℂ) (a : A) : SchwartzMap B ℂ :=
  SchwartzMap.compCLM ℂ (g := fun b : B => (a, b))
    (by
      have := ((ContinuousLinearMap.inr ℝ A B).hasTemperateGrowth).add (Function.HasTemperateGrowth.const ((a, 0) : A × B))
      convert this using 1
      ext z <;> simp)
    ⟨1, 1, fun z => by
      have : ‖z‖ ≤ ‖((a, z) : A × B)‖ := le_max_right _ _
      simp only [pow_one, one_mul]; linarith⟩ Ψ
@[simp] theorem s1_ap (Ψ : SchwartzMap (A × B) ℂ) (a : A) (b : B) : s1 Ψ b a = Ψ (a, b) := rfl
@[simp] theorem s2_ap (Ψ : SchwartzMap (A × B) ℂ) (a : A) (b : B) : s2 Ψ a b = Ψ (a, b) := rfl
theorem inv_one_add_norm_prod_pow_le (M N : ℕ) (a : A) (b : B) : ((1 + ‖(a, b)‖) ^ (M + N))⁻¹ ≤ ((1 + ‖a‖) ^ M)⁻¹ * ((1 + ‖b‖) ^ N)⁻¹ := by
  rw [pow_add, mul_inv]
  have h1 : ‖a‖ ≤ ‖(a, b)‖ := le_max_left _ _
  have h2 : ‖b‖ ≤ ‖(a, b)‖ := le_max_right _ _
  gcongr
end sl
variable {N : ℕ}
abbrev FinCoordinateSpace (𝕜 : Type) [RCLike 𝕜] (N : ℕ) := Fin N → 𝕜
def cE : (𝕜 × FinCoordinateSpace 𝕜 N) ≃L[ℝ] FinCoordinateSpace 𝕜 (N + 1) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (N + 1) => 𝕜)).toContinuousLinearEquiv
@[simp] theorem cE_apply_eq_cons (x : 𝕜) (y : FinCoordinateSpace 𝕜 N) : cE (x, y) = (Fin.cons x y : FinCoordinateSpace 𝕜 (N + 1)) := rfl
theorem piS (μ : Fin (N + 1) → Measure 𝕜) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (cE (𝕜 := 𝕜) (N := N)) ((μ 0).prod (Measure.pi fun j : Fin N => μ j.succ)) (Measure.pi μ) := by
  have := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [show (fun j => μ (Fin.succAbove 0 j)) = fun j : Fin N => μ j.succ from funext fun j => by rw [Fin.zero_succAbove]] at this
  convert this using 1
  ext ⟨x, y⟩ a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [MeasurableEquiv.piFinSuccAbove]
theorem nE (x : 𝕜) (y : FinCoordinateSpace 𝕜 N) : ‖(x, y)‖ ≤ ‖(cE (x, y) : FinCoordinateSpace 𝕜 (N + 1))‖ := by
  refine max_le (by simpa using norm_le_pi_norm (cE (x, y) : FinCoordinateSpace 𝕜 (N + 1)) 0) ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by simpa using norm_le_pi_norm (cE (x, y) : FinCoordinateSpace 𝕜 (N + 1)) j.succ
theorem mE : MeasurableEmbedding (cE (𝕜 := 𝕜) (N := N)) := (cE (𝕜 := 𝕜) (N := N)).toHomeomorph.measurableEmbedding
theorem Tm.cons {μ : Fin (N + 1) → Measure 𝕜} [∀ a, SigmaFinite (μ a)] {w₀ : 𝕜 → ℂ} {W : FinCoordinateSpace 𝕜 N → ℂ} (m0 : Measurable w₀)
    (mW : Measurable W) (h0 : Tm (μ 0) w₀) (h1 : Tm (Measure.pi fun j : Fin N => μ j.succ) W) :
    Tm (Measure.pi μ) fun z => w₀ (z 0) * W fun j => z j.succ := by
  obtain ⟨M, hM⟩ := h0
  obtain ⟨M', hM'⟩ := h1
  refine ⟨M + M', ((piS μ).integrable_comp_emb mE).1 ?_⟩
  have m1 : Measurable fun p : 𝕜 × FinCoordinateSpace 𝕜 N => w₀ p.1 * W p.2 := (m0.comp measurable_fst).mul (mW.comp measurable_snd)
  refine (hM.mul_prod hM').mono' ?_ (ae_of_all _ fun p => ?_)
  · have : Measurable fun p : 𝕜 × FinCoordinateSpace 𝕜 N => ((1 + ‖cE p‖) ^ (M + M'))⁻¹ * ‖w₀ p.1 * W p.2‖ :=
      ((continuous_inv_one_add_norm_pow _).measurable.comp cE.continuous.measurable).mul m1.norm
    refine this.aestronglyMeasurable.congr (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp
  · obtain ⟨x, y⟩ := p
    simp only [Function.comp, cE_apply_eq_cons, Fin.cons_zero, Fin.cons_succ, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_norm, abs_mul]
    have h1 := inv_one_add_norm_prod_pow_le M M' x y
    have h2 : ((1 + ‖(Fin.cons x y : FinCoordinateSpace 𝕜 (N + 1))‖) ^ (M + M'))⁻¹ ≤ ((1 + ‖(x, y)‖) ^ (M + M'))⁻¹ := by
      have := nE x y
      rw [cE_apply_eq_cons] at this
      gcongr
    rw [abs_of_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _) : 0 < 1 + ‖(Fin.cons x y : FinCoordinateSpace 𝕜 (N + 1))‖)]
    calc _ ≤ ((1 + ‖x‖) ^ M)⁻¹ * ((1 + ‖y‖) ^ M')⁻¹ * (‖w₀ x‖ * ‖W y‖) := by
          exact mul_le_mul_of_nonneg_right (h2.trans h1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
section ints
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
theorem exists_integrable_inv_one_add_norm_pow (μ : Measure A) [μ.HasTemperateGrowth] : ∃ R : ℕ, Integrable (fun x : A => ((1 + ‖x‖) ^ R)⁻¹) μ := by
  refine ⟨μ.integrablePower, (Measure.integrable_pow_neg_integrablePower μ).congr (ae_of_all _ fun x => ?_)⟩
  simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)]
theorem sl_int1 (μ : Measure A) [μ.HasTemperateGrowth] (Ψ : SchwartzMap (A × B) ℂ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ∫ a, ‖Ψ (a, b)‖ ∂μ ≤ C * ((1 + ‖b‖) ^ M)⁻¹ := by
  obtain ⟨R, hR⟩ := exists_integrable_inv_one_add_norm_pow μ
  obtain ⟨C, c0, hC⟩ := schwartz_le_inv_one_add_norm_pow Ψ (R + M)
  refine ⟨C * ∫ a, ((1 + ‖a‖) ^ R)⁻¹ ∂μ, mul_nonneg c0 (integral_nonneg fun a => by positivity), fun b => ?_⟩
  have : ∫ a, ‖Ψ (a, b)‖ ∂μ ≤ ∫ a, C * ((1 + ‖a‖) ^ R)⁻¹ * ((1 + ‖b‖) ^ M)⁻¹ ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun a => norm_nonneg _) ((hR.const_mul C).mul_const _) (ae_of_all _ fun a => ?_)
    refine (hC (a, b)).trans ?_
    beta_reduce
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_one_add_norm_prod_pow_le R M a b) c0
  refine this.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul]
theorem sl_int2 (μ : Measure B) [μ.HasTemperateGrowth] (Ψ : SchwartzMap (A × B) ℂ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∫ b, ‖Ψ (a, b)‖ ∂μ ≤ C * ((1 + ‖a‖) ^ M)⁻¹ := by
  obtain ⟨R, hR⟩ := exists_integrable_inv_one_add_norm_pow μ
  obtain ⟨C, c0, hC⟩ := schwartz_le_inv_one_add_norm_pow Ψ (M + R)
  refine ⟨C * ∫ b, ((1 + ‖b‖) ^ R)⁻¹ ∂μ, mul_nonneg c0 (integral_nonneg fun a => by positivity), fun a => ?_⟩
  have : ∫ b, ‖Ψ (a, b)‖ ∂μ ≤ ∫ b, C * ((1 + ‖b‖) ^ R)⁻¹ * ((1 + ‖a‖) ^ M)⁻¹ ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun a => norm_nonneg _) ((hR.const_mul C).mul_const _) (ae_of_all _ fun b => ?_)
    refine (hC (a, b)).trans ?_
    beta_reduce
    rw [mul_assoc, mul_comm (((1 + ‖b‖) ^ R)⁻¹)]
    exact mul_le_mul_of_nonneg_left (inv_one_add_norm_prod_pow_le M R a b) c0
  refine this.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul]
end ints
theorem norm_ft_le_integral_norm {ι : Type} [Fintype ι] (b : Bool) (f : (ι → 𝕜) → ℂ) (y : ι → 𝕜) :
    ‖ft b f y‖ ≤ (dk 𝕜 : ℝ) ^ Fintype.card ι * ∫ x, ‖f x‖ := by
  rw [ft, norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) (by positivity)
  simp [norm_ps]
theorem f1_norm_le (b : Bool) (f : 𝕜 → ℂ) (y : 𝕜) : ‖f1 b f y‖ ≤ (dk 𝕜 : ℝ) * ∫ x, ‖f x‖ := by
  rw [f1, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) (by positivity)
  simp [norm_ps]
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
instance hY {ι : Type} [Fintype ι] : (volume : Measure (ι → 𝕜)).HasTemperateGrowth := Measure.IsAddHaarMeasure.instHasTemperateGrowth
instance hP {ι : Type} [Fintype ι] : (Measure.pi fun _ : ι => (volume : Measure 𝕜)).HasTemperateGrowth := hY
def SchwartzConsCoords (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) : SchwartzMap (𝕜 × FinCoordinateSpace 𝕜 N) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cE Ξ
@[simp] theorem Ps_ap (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (p : 𝕜 × FinCoordinateSpace 𝕜 N) : SchwartzConsCoords Ξ p = Ξ (cE p) := rfl
def PartialFourierTransform₄ (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (x : 𝕜) (y : FinCoordinateSpace 𝕜 N) : ℂ := ft true (s2 (SchwartzConsCoords Ξ) x) y
theorem Fp_b1 (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖PartialFourierTransform₄ Ξ x y‖ ≤ C * ((1 + ‖x‖) ^ M)⁻¹ := by
  obtain ⟨C, c0, h⟩ := sl_int2 (volume : Measure (FinCoordinateSpace 𝕜 N)) (SchwartzConsCoords Ξ) M
  refine ⟨(dk 𝕜 : ℝ) ^ Fintype.card (Fin N) * C, by positivity, fun x y => (norm_ft_le_integral_norm _ _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (by positivity)
theorem dot_cons (x z : 𝕜) (y y' : FinCoordinateSpace 𝕜 N) :
    dotProduct (Fin.cons x y' : FinCoordinateSpace 𝕜 (N + 1)) (Fin.cons z y : FinCoordinateSpace 𝕜 (N + 1)) = x * z + dotProduct y' y := by
  simp [dotProduct, Fin.sum_univ_succ]
theorem int_bdd {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hf : Integrable f μ) (hg : Measurable g)
    (h : ∀ x, ‖g x‖ = 1) : Integrable (fun x => f x * g x) μ :=
  hf.mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x => by simp [h])
theorem dot_cont {ι : Type} [Fintype ι] : Continuous fun p : (ι → 𝕜) × (ι → 𝕜) => dotProduct p.1 p.2 := by
  unfold dotProduct; fun_prop
theorem ft_cons_eq_f1_slice (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (z : 𝕜) (y : FinCoordinateSpace 𝕜 N) :
    ft true Ξ (Fin.cons z y) = f1 true (fun x => PartialFourierTransform₄ Ξ x y) z := by
  have vp := piS (𝕜 := 𝕜) (N := N) fun _ => volume
  have hi : Integrable (fun p : 𝕜 × FinCoordinateSpace 𝕜 N => Ξ (cE p) * ps true (dotProduct (cE p) (Fin.cons z y : FinCoordinateSpace 𝕜 (N + 1))))
      ((volume : Measure 𝕜).prod (volume : Measure (FinCoordinateSpace 𝕜 N))) := by
    have h1 := (vp.integrable_comp_emb mE).2 Ξ.integrable
    refine int_bdd h1 (Continuous.measurable ?_) fun x => norm_ps _ _
    exact (ps_cont true).comp (dot_cont.comp (cE.continuous.prodMk continuous_const))
  rw [ft, f1]
  have e : ∫ u : FinCoordinateSpace 𝕜 (N + 1), Ξ u * ps true (dotProduct u (Fin.cons z y : FinCoordinateSpace 𝕜 (N + 1))) =
      ∫ p : 𝕜 × FinCoordinateSpace 𝕜 N, Ξ (cE p) * ps true (dotProduct (cE p) (Fin.cons z y : FinCoordinateSpace 𝕜 (N + 1))) ∂((volume : Measure 𝕜).prod (volume : Measure (FinCoordinateSpace 𝕜 N))) :=
    (vp.integral_comp mE _).symm
  rw [e, integral_prod _ hi, Fintype.card_fin, pow_succ', mul_assoc]
  congr 1
  simp only [PartialFourierTransform₄, ft, Fintype.card_fin, s2_ap, Ps_ap, cE_apply_eq_cons, dot_cons, ps_add]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y' => ?_)
  simp only
  ring
theorem Fp_cont (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) : Continuous fun p : 𝕜 × FinCoordinateSpace 𝕜 N => PartialFourierTransform₄ Ξ p.1 p.2 := by
  obtain ⟨R, hR⟩ := exists_integrable_inv_one_add_norm_pow (volume : Measure (FinCoordinateSpace 𝕜 N))
  obtain ⟨C, c0, hC⟩ := schwartz_le_inv_one_add_norm_pow (SchwartzConsCoords Ξ) (0 + R)
  simp only [PartialFourierTransform₄, ft]
  refine continuous_const.mul (continuous_of_dominated (bound := fun y' => C * ((1 + ‖y'‖) ^ R)⁻¹) (fun p => ?_) (fun p => ae_of_all _ fun y' => ?_)
    (hR.const_mul C) (ae_of_all _ fun y' => ?_))
  · exact (Continuous.mul (s2 (SchwartzConsCoords Ξ) p.1).continuous ((ps_cont true).comp (dot_cont.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
  · rw [norm_mul, norm_ps, mul_one, s2_ap]
    refine (hC _).trans (mul_le_mul_of_nonneg_left ((inv_one_add_norm_prod_pow_le 0 R _ _).trans (le_of_eq ?_)) c0)
    simp
  · simp only [s2_ap]
    exact Continuous.mul ((SchwartzConsCoords Ξ).continuous.comp (continuous_fst.prodMk continuous_const))
      ((ps_cont true).comp (dot_cont.comp (continuous_const.prodMk continuous_snd)))
theorem continuous_partialFourier (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (y : FinCoordinateSpace 𝕜 N) : Continuous fun x => PartialFourierTransform₄ Ξ x y := by
  have h : Continuous fun x : 𝕜 => (x, y) := Continuous.prodMk continuous_id continuous_const
  have := (Fp_cont Ξ).comp h
  exact this
theorem Fp_x_int (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (y : FinCoordinateSpace 𝕜 N) : Integrable fun x => PartialFourierTransform₄ Ξ x y := by
  obtain ⟨R, hR⟩ := exists_integrable_inv_one_add_norm_pow (volume : Measure 𝕜)
  obtain ⟨C, c0, hC⟩ := Fp_b1 Ξ R
  exact (hR.const_mul C).mono' (continuous_partialFourier Ξ y).aestronglyMeasurable (ae_of_all _ fun x => hC x y)
theorem exists_schwartz_slice_with_transform (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (y : FinCoordinateSpace 𝕜 N) : ∃ φ : SchwartzMap 𝕜 ℂ, (⇑φ = fun x => PartialFourierTransform₄ Ξ x y) ∧
    (f1 true φ = fun z => ft true Ξ (Fin.cons z y)) ∧ (⇑φ = f1 false fun z => ft true Ξ (Fin.cons z y)) := by
  obtain ⟨H, hH⟩ := exists_schwartz_eq_ft true Ξ
  have e : (⇑(s1 (SchwartzConsCoords H) y) : 𝕜 → ℂ) = fun z => ft true Ξ (Fin.cons z y) := by
    ext z; rw [← hH]; rfl
  have hf : f1 true (fun x => PartialFourierTransform₄ Ξ x y) = fun z => ft true Ξ (Fin.cons z y) := by
    ext z; rw [ft_cons_eq_f1_slice]
  have hinv := inv1 (f := fun x => PartialFourierTransform₄ Ξ x y) (continuous_partialFourier Ξ y) (Fp_x_int Ξ y)
    (by rw [hf, ← e]; exact (s1 (SchwartzConsCoords H) y).integrable)
  obtain ⟨φ, hφ⟩ := exists_schwartz_eq_f1 false (s1 (SchwartzConsCoords H) y)
  have e1 : (⇑φ : 𝕜 → ℂ) = fun x => PartialFourierTransform₄ Ξ x y := by rw [hφ, e, ← hf, hinv]
  exact ⟨φ, e1, by rw [e1, hf], by rw [hφ, e]⟩
theorem Fp_b2 (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖PartialFourierTransform₄ Ξ x y‖ ≤ C * ((1 + ‖y‖) ^ M)⁻¹ := by
  obtain ⟨H, hH⟩ := exists_schwartz_eq_ft true Ξ
  obtain ⟨C, c0, h⟩ := sl_int1 (volume : Measure 𝕜) (SchwartzConsCoords H) M
  refine ⟨(dk 𝕜 : ℝ) * C, by positivity, fun x y => ?_⟩
  obtain ⟨φ, h1, -, h3⟩ := exists_schwartz_slice_with_transform Ξ y
  have : PartialFourierTransform₄ Ξ x y = f1 false (fun z => ft true Ξ (Fin.cons z y)) x := by rw [← h3, h1]
  rw [this]
  refine (f1_norm_le _ _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (h y)) (by positivity)
  simp only [← hH]
  rfl
theorem Fp_dec (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) (M M' : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
    ‖PartialFourierTransform₄ Ξ x y‖ ≤ C * (((1 + ‖x‖) ^ M)⁻¹ * ((1 + ‖y‖) ^ M')⁻¹) := by
  obtain ⟨C₁, c1, h1⟩ := Fp_b1 Ξ (2 * M)
  obtain ⟨C₂, c2, h2⟩ := Fp_b2 Ξ (2 * M')
  refine ⟨C₁ + C₂, by positivity, fun x y => ?_⟩
  set a := ((1 + ‖x‖) ^ M)⁻¹ with ha
  set b := ((1 + ‖y‖) ^ M')⁻¹ with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have e1 : ((1 + ‖x‖) ^ (2 * M))⁻¹ = a ^ 2 := by rw [ha, inv_pow, ← pow_mul, mul_comm]
  have e2 : ((1 + ‖y‖) ^ (2 * M'))⁻¹ = b ^ 2 := by rw [hb, inv_pow, ← pow_mul, mul_comm]
  have g1 := h1 x y
  have g2 := h2 x y
  rw [e1] at g1
  rw [e2] at g2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  calc ‖PartialFourierTransform₄ Ξ x y‖ ^ 2 = ‖PartialFourierTransform₄ Ξ x y‖ * ‖PartialFourierTransform₄ Ξ x y‖ := sq _
    _ ≤ (C₁ * a ^ 2) * (C₂ * b ^ 2) := mul_le_mul g1 g2 (norm_nonneg _) (by positivity)
    _ ≤ (C₁ + C₂) ^ 2 * (a ^ 2 * b ^ 2) := by
      have : C₁ * C₂ ≤ (C₁ + C₂) ^ 2 := by nlinarith [mul_nonneg c1 c2, sq_nonneg C₁, sq_nonneg C₂]
      calc _ = (C₁ * C₂) * (a ^ 2 * b ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
structure OneVariableFunctionalEquation (ν : Measure 𝕜) (w : 𝕜 → ℂ) (ν' : Measure 𝕜) (w' : 𝕜 → ℂ) (c : ℂ) : Prop where
  mw : Measurable w
  mw' : Measurable w'
  t : Tm ν w
  t' : Tm ν' w'
  fe : ∀ φ : SchwartzMap 𝕜 ℂ, ∫ x, f1 true φ x * w x ∂ν = c * ∫ x, φ x * w' x ∂ν'
theorem mprod {N : ℕ} {w : Fin N → 𝕜 → ℂ} (h : ∀ a, Measurable (w a)) : Measurable fun y : FinCoordinateSpace 𝕜 N => ∏ a, w a (y a) :=
  Finset.measurable_prod _ fun a _ => (h a).comp (measurable_pi_apply a)
theorem step {N : ℕ} {ν ν' : Fin (N + 1) → Measure 𝕜} [∀ a, SigmaFinite (ν a)] [∀ a, SigmaFinite (ν' a)] {w₀ w₀' : 𝕜 → ℂ}
    {W W' : FinCoordinateSpace 𝕜 N → ℂ} {c₀ Γ : ℂ} (h0 : OneVariableFunctionalEquation (ν 0) w₀ (ν' 0) w₀' c₀) (mW : Measurable W) (mW' : Measurable W')
    (tW : Tm (Measure.pi fun j : Fin N => ν j.succ) W) (tW' : Tm (Measure.pi fun j : Fin N => ν' j.succ) W')
    (hI : ∀ Ξ : SchwartzMap (FinCoordinateSpace 𝕜 N) ℂ, ∫ y, ft true Ξ y * W y ∂Measure.pi (fun j : Fin N => ν j.succ) =
      Γ * ∫ y, Ξ y * W' y ∂Measure.pi (fun j : Fin N => ν' j.succ)) (Ξ : SchwartzMap (FinCoordinateSpace 𝕜 (N + 1)) ℂ) :
    ∫ z, ft true Ξ z * (w₀ (z 0) * W fun j => z j.succ) ∂Measure.pi ν =
      (c₀ * Γ) * ∫ z, Ξ z * (w₀' (z 0) * W' fun j => z j.succ) ∂Measure.pi ν' := by
  set P := Measure.pi fun j : Fin N => ν j.succ with hP
  set P' := Measure.pi fun j : Fin N => ν' j.succ with hP'
  obtain ⟨H, hH⟩ := exists_schwartz_eq_ft true Ξ
  have mt : ∀ {w : 𝕜 → ℂ} {V : FinCoordinateSpace 𝕜 N → ℂ}, Measurable w → Measurable V →
      Measurable fun z : FinCoordinateSpace 𝕜 (N + 1) => w (z 0) * V fun j => z j.succ := fun m m' =>
    (m.comp (measurable_pi_apply 0)).mul (m'.comp (CompatibilityTheory.measurable_pi_lambda _ fun j => measurable_pi_apply _))
  have i1 : Integrable (fun p : 𝕜 × FinCoordinateSpace 𝕜 N => H (cE p) * (w₀ p.1 * W p.2)) ((ν 0).prod P) := by
    have := integrable_schwartz_mul_tempered (mt h0.mw mW) (Tm.cons h0.mw mW h0.t tW) H
    have := ((piS ν).integrable_comp_emb mE).2 this
    refine this.congr (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp
  have i3 : Integrable (fun p : 𝕜 × FinCoordinateSpace 𝕜 N => Ξ (cE p) * (w₀' p.1 * W' p.2)) ((ν' 0).prod P') := by
    have := integrable_schwartz_mul_tempered (mt h0.mw' mW') (Tm.cons h0.mw' mW' h0.t' tW') Ξ
    have := ((piS ν').integrable_comp_emb mE).2 this
    refine this.congr (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp
  have i2 : Integrable (Function.uncurry fun x y => PartialFourierTransform₄ Ξ x y * (w₀' x * W y)) ((ν' 0).prod P) := by
    obtain ⟨M, hM⟩ := h0.t'
    obtain ⟨M', hM'⟩ := tW
    obtain ⟨C, c0, hC⟩ := Fp_dec Ξ M M'
    have m1 : Measurable fun p : 𝕜 × FinCoordinateSpace 𝕜 N => PartialFourierTransform₄ Ξ p.1 p.2 * (w₀' p.1 * W p.2) :=
      (Fp_cont Ξ).measurable.mul ((h0.mw'.comp measurable_fst).mul (mW.comp measurable_snd))
    refine ((hM.mul_prod hM').const_mul C).mono' m1.aestronglyMeasurable (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp only [Function.uncurry, norm_mul]
    calc _ ≤ C * (((1 + ‖x‖) ^ M)⁻¹ * ((1 + ‖y‖) ^ M')⁻¹) * (‖w₀' x‖ * ‖W y‖) :=
          mul_le_mul_of_nonneg_right (hC x y) (by positivity)
      _ = _ := by ring
  have e1 : ∫ z, ft true Ξ z * (w₀ (z 0) * W fun j => z j.succ) ∂Measure.pi ν =
      ∫ p, H (cE p) * (w₀ p.1 * W p.2) ∂((ν 0).prod P) := by
    rw [← (piS ν).integral_comp mE]
    refine integral_congr_ae (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp [← hH]
  have e2 : ∫ z, Ξ z * (w₀' (z 0) * W' fun j => z j.succ) ∂Measure.pi ν' =
      ∫ p, Ξ (cE p) * (w₀' p.1 * W' p.2) ∂((ν' 0).prod P') := by
    rw [← (piS ν').integral_comp mE]
    refine integral_congr_ae (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp
  rw [e1, e2, integral_prod_symm _ i1, integral_prod _ i3]
  have e3 : ∀ y, ∫ z, H (cE (z, y)) * (w₀ z * W y) ∂ν 0 = c₀ * ∫ x, PartialFourierTransform₄ Ξ x y * (w₀' x * W y) ∂ν' 0 := fun y => by
    obtain ⟨φ, h1, h2, -⟩ := exists_schwartz_slice_with_transform Ξ y
    have := h0.fe φ
    rw [h2, h1] at this
    have a1 : ∀ z, H (cE (z, y)) * (w₀ z * W y) = (ft true Ξ (Fin.cons z y) * w₀ z) * W y := fun z => by
      rw [hH, ← mul_assoc]; rfl
    have a2 : ∀ x, PartialFourierTransform₄ Ξ x y * (w₀' x * W y) = (PartialFourierTransform₄ Ξ x y * w₀' x) * W y := fun x => by rw [mul_assoc]
    simp only [a1, a2]
    rw [integral_mul_const, integral_mul_const, this, mul_assoc]
  simp only [e3]
  rw [integral_const_mul]
  have sw := integral_integral_swap i2
  rw [← sw, mul_assoc]
  congr 1
  have e4 : ∀ x, ∫ y, PartialFourierTransform₄ Ξ x y * (w₀' x * W y) ∂P = Γ * ∫ y, Ξ (cE (x, y)) * (w₀' x * W' y) ∂P' := fun x => by
    have := hI (s2 (SchwartzConsCoords Ξ) x)
    have a1 : ∀ y, PartialFourierTransform₄ Ξ x y * (w₀' x * W y) = w₀' x * (ft true (s2 (SchwartzConsCoords Ξ) x) y * W y) := fun y => by
      simp only [PartialFourierTransform₄]; ring
    have a2 : ∀ y, Ξ (cE (x, y)) * (w₀' x * W' y) = w₀' x * (s2 (SchwartzConsCoords Ξ) x y * W' y) := fun y => by
      simp only [s2_ap, Ps_ap]; ring
    simp only [a1, a2]
    rw [integral_const_mul, integral_const_mul, this]
    ring
  simp only [e4]
  rw [integral_const_mul]
theorem tensor : ∀ (N : ℕ) (ν ν' : Fin N → Measure 𝕜) [∀ a, SigmaFinite (ν a)] [∀ a, SigmaFinite (ν' a)] (w w' : Fin N → 𝕜 → ℂ)
    (c : Fin N → ℂ), (∀ a, OneVariableFunctionalEquation (ν a) (w a) (ν' a) (w' a) (c a)) →
    Tm (Measure.pi ν) (fun y => ∏ a, w a (y a)) ∧ Tm (Measure.pi ν') (fun y => ∏ a, w' a (y a)) ∧
    ∀ Ξ : SchwartzMap (FinCoordinateSpace 𝕜 N) ℂ, ∫ y, ft true Ξ y * ∏ a, w a (y a) ∂Measure.pi ν =
      (∏ a, c a) * ∫ y, Ξ y * ∏ a, w' a (y a) ∂Measure.pi ν' := by
  intro N
  induction N with
  | zero =>
    intro ν ν' _ _ w w' c h
    have e : ∀ μ : Fin 0 → Measure 𝕜, Measure.pi μ = Measure.dirac (default : FinCoordinateSpace 𝕜 0) := fun μ => by
      rw [Measure.pi_of_empty]; congr 1
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, fun Ξ => ?_⟩
    · rw [e]; exact Integrable.of_finite
    · rw [e]; exact Integrable.of_finite
    · have v : (volume : Measure (FinCoordinateSpace 𝕜 0)) = Measure.dirac (default : FinCoordinateSpace 𝕜 0) := e _
      simp [e, ft, v, ps_eq]
  | succ N ih =>
    intro ν ν' _ _ w w' c h
    obtain ⟨t1, t2, t3⟩ := ih (fun j => ν j.succ) (fun j => ν' j.succ) (fun j => w j.succ) (fun j => w' j.succ)
      (fun j => c j.succ) fun j => h j.succ
    have mW := mprod fun j => (h (Fin.succ j)).mw
    have mW' := mprod fun j => (h (Fin.succ j)).mw'
    have sw : (fun y : FinCoordinateSpace 𝕜 (N + 1) => ∏ a, w a (y a)) = fun z => w 0 (z 0) * (fun y : FinCoordinateSpace 𝕜 N => ∏ j : Fin N, w j.succ (y j)) fun j => z j.succ :=
      funext fun z => Fin.prod_univ_succ _
    have sw' : (fun y : FinCoordinateSpace 𝕜 (N + 1) => ∏ a, w' a (y a)) = fun z => w' 0 (z 0) * (fun y : FinCoordinateSpace 𝕜 N => ∏ j : Fin N, w' j.succ (y j)) fun j => z j.succ :=
      funext fun z => Fin.prod_univ_succ _
    refine ⟨?_, ?_, fun Ξ => ?_⟩
    · rw [sw]
      exact Tm.cons (W := fun y : FinCoordinateSpace 𝕜 N => ∏ j : Fin N, w j.succ (y j)) (h 0).mw mW (h 0).t t1
    · rw [sw']
      exact Tm.cons (W := fun y : FinCoordinateSpace 𝕜 N => ∏ j : Fin N, w' j.succ (y j)) (h 0).mw' mW' (h 0).t' t2
    · have st := step (W := fun y : FinCoordinateSpace 𝕜 N => ∏ j : Fin N, w j.succ (y j)) (W' := fun y : FinCoordinateSpace 𝕜 N => ∏ j : Fin N, w' j.succ (y j)) (h 0) mW mW' t1 t2 t3 Ξ
      rw [Fin.prod_univ_succ]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (st.trans ?_)
      · exact congrArg _ (congrFun sw z)
      · refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => ?_))
        exact congrArg _ (congrFun sw' z).symm
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
theorem ab_nr {x : 𝕜} (hx : x ≠ 0) (a : ℂ) : ‖ab x a‖ = ‖x‖ ^ (dk 𝕜 * a.re) := by
  unfold ab; rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hx)]; simp
theorem norm_characterFamily (C : CF 𝕜) (i : C.I) (u : ℂ) {x : 𝕜} (hx : x ≠ 0) : ‖C.ch i u x‖ = ‖x‖ ^ (dk 𝕜 * u.re) := by
  rw [C.sh i u x hx, norm_mul, C.nm i x hx, one_mul, ab_nr hx]
theorem integrable_weight_mul_norm_rpow {a : ℝ} (ha : -(dk 𝕜 : ℝ) < a) (hb : a < 0) : Integrable fun x : 𝕜 => ((1 + ‖x‖) ^ 2)⁻¹ * ‖x‖ ^ a := by
  refine (integrable_fun_norm_addHaar volume (f := fun r : ℝ => ((1 + r) ^ 2)⁻¹ * r ^ a)).2 ?_
  simp only [smul_eq_mul]
  have d1 : 1 ≤ dk 𝕜 := Module.finrank_pos
  have d2 : ((dk 𝕜 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast RCLike.finrank_le_two 𝕜
  have dc : ((dk 𝕜 - 1 : ℕ) : ℝ) = (dk 𝕜 : ℝ) - 1 := by rw [Nat.cast_sub d1]; simp
  have hm : Measurable fun r : ℝ => r ^ (dk 𝕜 - 1) * (((1 + r) ^ 2)⁻¹ * r ^ a) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun r : ℝ => r ^ ((dk 𝕜 : ℝ) - 1 + a)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine Integrable.mono' h1 hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))
    have r0 : 0 < r := hr.1
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add r0, ← dc, Real.rpow_natCast]
    have : ((1 + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have p : 0 ≤ r ^ (dk 𝕜 - 1) * r ^ a := by positivity
    calc _ = (r ^ (dk 𝕜 - 1) * r ^ a) * ((1 + r) ^ 2)⁻¹ := by ring
      _ ≤ (r ^ (dk 𝕜 - 1) * r ^ a) * 1 := mul_le_mul_of_nonneg_left this p
      _ = _ := mul_one _
  · have h1 : IntegrableOn (fun r : ℝ => r ^ ((dk 𝕜 : ℝ) - 1 + a + (-2 : ℝ))) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine Integrable.mono' h1 hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
    have r0 : 0 < r := lt_trans one_pos hr
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add r0, Real.rpow_add r0, ← dc, Real.rpow_natCast]
    have : ((1 + r) ^ 2)⁻¹ ≤ r ^ (-2 : ℝ) := by
      rw [Real.rpow_neg r0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (by gcongr; linarith)
    have p : 0 ≤ r ^ (dk 𝕜 - 1) * r ^ a := by positivity
    calc _ = (r ^ (dk 𝕜 - 1) * r ^ a) * ((1 + r) ^ 2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this p
theorem ae_ne0 : ∀ᵐ x : 𝕜, x ≠ 0 := by
  have : (volume : Measure 𝕜) {0} = 0 := measure_singleton 0
  exact compl_mem_ae_iff.2 this
theorem tempered_of_norm_eq_rpow {w : 𝕜 → ℂ} (mw : Measurable w) {a : ℝ} (ha : -(dk 𝕜 : ℝ) < a) (hb : a < 0)
    (h : ∀ x, x ≠ 0 → ‖w x‖ = ‖x‖ ^ a) : Tm volume w := by
  refine ⟨2, (integrable_weight_mul_norm_rpow ha hb).congr ?_⟩
  filter_upwards [ae_ne0 (𝕜 := 𝕜)] with x hx
  rw [h x hx]
theorem ps0 (b : Bool) : ps b (0 : 𝕜) = 1 := by simp [ps_eq]
theorem tate_functional_equation_pair (C : CF 𝕜) (i : C.I) (v : ℂ) (h0 : 0 < v.re) (h1 : v.re < 1) :
    OneVariableFunctionalEquation volume (fun x => (C.ch i v x)⁻¹) volume (C.ch i (v - 1)) (C.gam i v) := by
  have dp := dkp (𝕜 := 𝕜)
  refine ⟨(C.ms i v).inv, C.ms i _, tempered_of_norm_eq_rpow (a := -(dk 𝕜 * v.re)) (C.ms i v).inv (by nlinarith) (by nlinarith) fun x hx => ?_,
    tempered_of_norm_eq_rpow (a := dk 𝕜 * (v.re - 1)) (C.ms i _) (by nlinarith) (by nlinarith) fun x hx => ?_, fun φ => ?_⟩
  · rw [norm_inv, norm_characterFamily C i v hx, Real.rpow_neg (norm_nonneg _)]
  · rw [norm_characterFamily C i _ hx]; simp
  · have := C.tate i v (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.funUnique (Fin 1) ℝ 𝕜) φ) h0 h1
    have e : ∀ x : 𝕜, ft true (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.funUnique (Fin 1) ℝ 𝕜) φ) (fun _ => x) = f1 true φ x := fun x => by
      have hv := (volume_preserving_funUnique (Fin 1) 𝕜).integral_comp' (fun t => φ t * ps true (t * x))
      rw [ft, f1, Fintype.card_fin, pow_one, ← hv]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [dotProduct]
    simp only [e] at this
    exact this
theorem pOP : OneVariableFunctionalEquation (volume : Measure 𝕜) (fun _ => 1) (Measure.dirac 0) (fun _ => 1) ((dk 𝕜 : ℂ)⁻¹) := by
  have dC : (dk 𝕜 : ℂ) ≠ 0 := by exact_mod_cast (dkp (𝕜 := 𝕜)).ne'
  refine ⟨measurable_const, measurable_const, ?_, ⟨0, by simp⟩, fun φ => ?_⟩
  · obtain ⟨R, hR⟩ := exists_integrable_inv_one_add_norm_pow (volume : Measure 𝕜)
    exact ⟨R, by simpa using hR⟩
  · obtain ⟨φ', h⟩ := exists_schwartz_eq_f1 true φ
    have := congrFun (inv1 φ.continuous φ.integrable (h ▸ φ'.integrable)) 0
    rw [f1] at this
    simp only [mul_zero, ps0, mul_one] at this
    simp only [mul_one, integral_dirac]
    rw [← this, inv_mul_cancel_left₀ dC]
theorem qOP : OneVariableFunctionalEquation (Measure.dirac 0) (fun _ => 1) (volume : Measure 𝕜) (fun _ => 1) (dk 𝕜 : ℂ) := by
  refine ⟨measurable_const, measurable_const, ⟨0, by simp⟩, ?_, fun φ => ?_⟩
  · obtain ⟨R, hR⟩ := exists_integrable_inv_one_add_norm_pow (volume : Measure 𝕜)
    exact ⟨R, by simpa using hR⟩
  · simp [f1, ps0]
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
theorem vpp {ι : Type} [Fintype ι] (s : ι → Set 𝕜) : (volume : Measure (ι → 𝕜)) (Set.pi univ s) = ∏ i, volume (s i) :=
  Measure.pi_pi (fun _ => (volume : Measure 𝕜)) s
theorem curry_mp (n m : ℕ) : MeasurePreserving (fun (f : Fin n × Fin m → 𝕜) (a : Fin n) (c : Fin m) => f (a, c)) volume volume := by
  have mc : Measurable (fun (f : Fin n × Fin m → 𝕜) (a : Fin n) (c : Fin m) => f (a, c)) :=
    CompatibilityTheory.measurable_pi_lambda _ fun a => CompatibilityTheory.measurable_pi_lambda _ fun c => measurable_pi_apply _
  refine ⟨mc, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ => Set.pi univ '' Set.pi univ fun _ : Fin m => {s : Set 𝕜 | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi) (fun _ => ?_) ?_).symm
  · exact Measure.FiniteSpanningSetsIn.pi fun _ => (volume : Measure 𝕜).toFiniteSpanningSetsIn
  · intro s hs
    choose t ht e using hs
    have mt : ∀ a c, MeasurableSet (t a c) := fun a c => ht a c (mem_univ _)
    have ms : MeasurableSet (Set.pi univ s) := by
      refine MeasurableSet.univ_pi fun a => ?_
      rw [← e a]
      exact MeasurableSet.univ_pi (mt a)
    rw [Measure.map_apply mc ms]
    have pre : (fun (f : Fin n × Fin m → 𝕜) (a : Fin n) (c : Fin m) => f (a, c)) ⁻¹' Set.pi univ s =
        Set.pi univ fun p : Fin n × Fin m => t p.1 p.2 := by
      ext f
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, ← e, Prod.forall]
    rw [pre, vpp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← e a, vpp]
def Q (n m : ℕ) : (Fin (n * m) → 𝕜) ≃L[ℝ] (Fin n → Fin m → 𝕜) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y a c => y (finProdFinEquiv (a, c))
    invFun := fun x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun y => by
      ext k
      exact congrArg y (finProdFinEquiv.apply_symm_apply k)
    right_inv := fun x => by ext a c; simp }
@[simp] theorem Q_ap (n m : ℕ) (y : Fin (n * m) → 𝕜) (a : Fin n) (c : Fin m) : Q n m y a c = y (finProdFinEquiv (a, c)) := rfl
theorem Q_mp (n m : ℕ) : MeasurePreserving (Q (𝕜 := 𝕜) n m) volume volume := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin n × Fin m => (volume : Measure 𝕜)) (finProdFinEquiv (m := n) (n := m)).symm
  have h2 := (curry_mp (𝕜 := 𝕜) n m).comp h1
  have eq : ⇑(Q (𝕜 := 𝕜) n m) = (fun (f : Fin n × Fin m → 𝕜) (a : Fin n) (c : Fin m) => f (a, c)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin m => 𝕜) (finProdFinEquiv (m := n) (n := m)).symm) := by
    funext y a c
    have e : ((a, c) : Fin n × Fin m) = finProdFinEquiv.symm (finProdFinEquiv (a, c)) := by simp
    simp only [Function.comp, MeasurableEquiv.coe_piCongrLeft, Q_ap]
    conv_rhs => rw [e]
    rw [Equiv.piCongrLeft_apply_apply]
  rw [eq]
  exact h2
theorem dot_Q (n m : ℕ) (u y : Fin (n * m) → 𝕜) : dotProduct u y = ∑ a, dotProduct (Q n m u a) (Q n m y a) := by
  simp only [dotProduct, Q_ap]
  rw [← Fintype.sum_prod_type' (f := fun a c => u (finProdFinEquiv (a, c)) * y (finProdFinEquiv (a, c)))]
  exact (Equiv.sum_comp finProdFinEquiv fun k => u k * y k).symm
theorem ft_comp_Q_eq_ftM {n m : ℕ} (b : Bool) (Θ : (Fin n → Fin m → 𝕜) → ℂ) (y : Fin (n * m) → 𝕜) :
    ft b (fun u => Θ (Q n m u)) y = matrixFourierTransform b Θ (Q n m y) := by
  rw [ft, matrixFourierTransform, Fintype.card_fin]
  congr 1
  rw [← (Q_mp n m).integral_comp (Q (𝕜 := 𝕜) n m).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [dot_Q n m u y]
theorem fs : MatrixFourierSchwartz₂ := fun 𝕜 _ n m b Θ => by
  obtain ⟨Φ', h⟩ := exists_schwartz_eq_ft b (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Q n m) Θ)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Q n m).symm Φ', ?_⟩
  ext y
  have := ft_comp_Q_eq_ftM b Θ ((Q n m).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [← this, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp, h]
  rfl
section
variable {K D : Type} [Fintype K] [Fintype D]
def mS (𝕜 : Type) [RCLike 𝕜] (A : Set K) (k : K) : Measure 𝕜 := if k ∈ A then volume else Measure.dirac 0
instance (A : Set K) (k : K) : SigmaFinite (mS 𝕜 A k) := by unfold mS; split_ifs <;> infer_instance
def ExtendByZero₉ (A : Set K) (f : D ≃ A) (b : D → 𝕜) (k : K) : 𝕜 := if h : k ∈ A then b (f.symm ⟨k, h⟩) else 0
theorem Se_apply_equiv {A : Set K} (f : D ≃ A) (b : D → 𝕜) (d : D) : ExtendByZero₉ A f b (f d) = b d := by
  simp [ExtendByZero₉, (f d).2]
theorem measurable_Se (A : Set K) (f : D ≃ A) : Measurable (ExtendByZero₉ (𝕜 := 𝕜) A f) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun k => ?_
  unfold ExtendByZero₉
  by_cases h : k ∈ A
  · simpa [h] using measurable_pi_apply _
  · simpa [h] using measurable_const
theorem map_extendByZero (A : Set K) (f : D ≃ A) : Measure.map (ExtendByZero₉ (𝕜 := 𝕜) A f) volume = Measure.pi (mS 𝕜 A) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_Se A f) (MeasurableSet.univ_pi hs)]
  by_cases h0 : ∀ k, k ∉ A → (0 : 𝕜) ∈ s k
  · have pre : ExtendByZero₉ A f ⁻¹' Set.pi univ s = Set.pi univ fun d => s (f d) := by
      ext b
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff]
      constructor
      · intro h d
        have := h (f d)
        rwa [Se_apply_equiv] at this
      · intro h k
        by_cases hk : k ∈ A
        · simpa [ExtendByZero₉, hk] using h (f.symm ⟨k, hk⟩)
        · simpa [ExtendByZero₉, hk] using h0 k hk
    rw [pre, vpp]
    have e : ∀ k, mS 𝕜 A k (s k) = if k ∈ A then volume (s k) else 1 := fun k => by
      by_cases hk : k ∈ A
      · simp [mS, hk]
      · simp [mS, hk, h0 k hk, Measure.dirac_apply' _ (hs k)]
    simp only [e]
    rw [← Finset.prod_filter, Finset.prod_subtype (p := fun k => k ∈ A) _ (by simp)]
    exact Equiv.prod_comp f fun a : A => volume (s a)
  · simp only [not_forall] at h0
    obtain ⟨k, hk, h1⟩ := h0
    have pre : ExtendByZero₉ A f ⁻¹' Set.pi univ s = ∅ := by
      ext b
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨k, by simpa [ExtendByZero₉, hk] using h1⟩
    rw [pre, measure_empty]
    refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
    simp [mS, hk, Measure.dirac_apply' _ (hs k), h1]
theorem norm_Se_le (A : Set K) (f : D ≃ A) (b : D → 𝕜) : ‖ExtendByZero₉ A f b‖ ≤ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  unfold ExtendByZero₉
  by_cases h : k ∈ A
  · simpa [h] using norm_le_pi_norm b _
  · simp [h]
theorem exists_integrable_comp_Se_of_tm {A : Set K} (f : D ≃ A) {W : (K → 𝕜) → ℂ} (mW : Measurable W) (h : Tm (Measure.pi (mS 𝕜 A)) W) :
    ∃ M : ℕ, Integrable fun b : D → 𝕜 => ((1 + ‖b‖) ^ M)⁻¹ * ‖W (ExtendByZero₉ A f b)‖ := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  rw [← map_extendByZero A f] at hM
  have m1 : Measurable fun x : K → 𝕜 => ((1 + ‖x‖) ^ M)⁻¹ * ‖W x‖ := (continuous_inv_one_add_norm_pow M).measurable.mul mW.norm
  have := (integrable_map_measure m1.aestronglyMeasurable (measurable_Se A f).aemeasurable).1 hM
  refine this.mono' (((continuous_inv_one_add_norm_pow M).measurable.mul (mW.comp (measurable_Se A f)).norm).aestronglyMeasurable) (ae_of_all _ fun b => ?_)
  simp only [Function.comp, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_norm]
  have := norm_Se_le A f b
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  gcongr
  exact le_trans (by linarith) (le_abs_self _)
end
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def pr (k : Fin (n * n)) : Fin n × Fin n := finProdFinEquiv.symm k
@[simp] theorem indexPair_finProdFinEquiv (p : Fin n × Fin n) : pr (finProdFinEquiv p) = p := by simp [pr]
@[simp] theorem finProdFinEquiv_indexPair (k : Fin (n * n)) : finProdFinEquiv (pr k) = k := finProdFinEquiv.apply_symm_apply k
def AU (n : ℕ) : Set (Fin (n * n)) := {k | (pr k).1 ≤ (pr k).2}
def LowerTriangularIndices (n : ℕ) : Set (Fin (n * n)) := {k | (pr k).2 ≤ (pr k).1}
def fU (n : ℕ) : UpperTriangularIndex n ≃ AU n where
  toFun p := ⟨finProdFinEquiv p.1, by show (pr _).1 ≤ (pr _).2; simpa using p.2⟩
  invFun k := ⟨pr k.1, k.2⟩
  left_inv p := Subtype.ext (by simp)
  right_inv k := Subtype.ext (by simp)
def fL (n : ℕ) : UpperTriangularIndex n ≃ LowerTriangularIndices n where
  toFun p := ⟨finProdFinEquiv (p.1.1.rev, p.1.2.rev), by show (pr _).2 ≤ (pr _).1; simpa [Fin.rev_le_rev] using p.2⟩
  invFun k := ⟨((pr k.1).1.rev, (pr k.1).2.rev), Fin.rev_le_rev.2 k.2⟩
  left_inv p := Subtype.ext (by simp)
  right_inv k := Subtype.ext (by simp)
theorem extendByZero_eq_upperTriangularMatrix (b : UpperTriangularIndex n → 𝕜) : Q n n (ExtendByZero₉ (AU n) (fU n) b) = uM b := by
  ext a c
  rw [Q_ap]
  by_cases h : a ≤ c
  · have := Se_apply_equiv (fU n) b ⟨(a, c), h⟩
    simp only [uM, h, dite_true]
    exact this
  · have : finProdFinEquiv (a, c) ∉ AU n := by
      show ¬ (pr _).1 ≤ (pr _).2
      simpa using h
    simp [ExtendByZero₉, uM, h, this]
theorem SL_Q (b : UpperTriangularIndex n → 𝕜) : Q n n (ExtendByZero₉ (LowerTriangularIndices n) (fL n) b) = lM b := by
  ext a c
  rw [Q_ap]
  by_cases h : c ≤ a
  · have h' : a.rev ≤ c.rev := Fin.rev_le_rev.2 h
    have := Se_apply_equiv (fL n) b ⟨(a.rev, c.rev), h'⟩
    have e : ((fL n ⟨(a.rev, c.rev), h'⟩ : LowerTriangularIndices n) : Fin (n * n)) = finProdFinEquiv (a, c) := by simp [fL]
    rw [e] at this
    simp only [lM, uM, h', dite_true]
    exact this
  · have : finProdFinEquiv (a, c) ∉ LowerTriangularIndices n := by
      show ¬ (pr _).2 ≤ (pr _).1
      simpa using h
    have h' : ¬ a.rev ≤ c.rev := fun e => h (Fin.rev_le_rev.1 e)
    simp [ExtendByZero₉, lM, uM, h', this]
section
variable (C : CF 𝕜) (i : Fin n → C.I) (v : Fin n → ℂ)
def wU (p : Fin n × Fin n) : 𝕜 → ℂ := if p.1 = p.2 then fun x => (C.ch (i p.1) (v p.1) x)⁻¹ else fun _ => 1
def diagonalCharWeight (p : Fin n × Fin n) : 𝕜 → ℂ := if p.1 = p.2 then C.ch (i p.1) (v p.1 - 1) else fun _ => 1
def cc (p : Fin n × Fin n) : ℂ := if p.1 = p.2 then C.gam (i p.1) (v p.1) else if p.1 < p.2 then (dk 𝕜 : ℂ)⁻¹ else dk 𝕜
theorem op (hv : ∀ a, 0 < (v a).re ∧ (v a).re < 1) (k : Fin (n * n)) :
    OneVariableFunctionalEquation (mS 𝕜 (AU n) k) (wU C i v (pr k)) (mS 𝕜 (LowerTriangularIndices n) k) (diagonalCharWeight C i v (pr k)) (cc C i v (pr k)) := by
  rcases lt_trichotomy (pr k).1 (pr k).2 with h | h | h
  · have a1 : k ∈ AU n := h.le
    have a2 : k ∉ LowerTriangularIndices n := not_le.2 h
    rw [show mS 𝕜 (AU n) k = volume from if_pos a1, show mS 𝕜 (LowerTriangularIndices n) k = Measure.dirac 0 from if_neg a2,
      show wU C i v (pr k) = fun _ => 1 from if_neg h.ne, show diagonalCharWeight C i v (pr k) = fun _ => 1 from if_neg h.ne,
      show cc C i v (pr k) = (dk 𝕜 : ℂ)⁻¹ from (if_neg h.ne).trans (if_pos h)]
    exact pOP
  · have a1 : k ∈ AU n := h.le
    have a2 : k ∈ LowerTriangularIndices n := h.ge
    rw [show mS 𝕜 (AU n) k = volume from if_pos a1, show mS 𝕜 (LowerTriangularIndices n) k = volume from if_pos a2,
      show wU C i v (pr k) = fun x => (C.ch (i (pr k).1) (v (pr k).1) x)⁻¹ from if_pos h,
      show diagonalCharWeight C i v (pr k) = C.ch (i (pr k).1) (v (pr k).1 - 1) from if_pos h,
      show cc C i v (pr k) = C.gam (i (pr k).1) (v (pr k).1) from if_pos h]
    exact tate_functional_equation_pair C _ _ (hv _).1 (hv _).2
  · have a1 : k ∉ AU n := not_le.2 h
    have a2 : k ∈ LowerTriangularIndices n := h.le
    rw [show mS 𝕜 (AU n) k = Measure.dirac 0 from if_neg a1, show mS 𝕜 (LowerTriangularIndices n) k = volume from if_pos a2,
      show wU C i v (pr k) = fun _ => 1 from if_neg h.ne', show diagonalCharWeight C i v (pr k) = fun _ => 1 from if_neg h.ne',
      show cc C i v (pr k) = (dk 𝕜 : ℂ) from (if_neg h.ne').trans (if_neg h.not_gt)]
    exact qOP
theorem prU (b : UpperTriangularIndex n → 𝕜) : ∏ k, wU C i v (pr k) (ExtendByZero₉ (AU n) (fU n) b k) = ∏ a, (C.ch (i a) (v a) (dU b a))⁻¹ := by
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single a]
  · have := Se_apply_equiv (fU n) b ⟨(a, a), le_rfl⟩
    simp only [indexPair_finProdFinEquiv, wU, if_true]
    congr 2
  · intro c _ hc
    simp [wU, hc.symm]
  · simp
theorem prL (b : UpperTriangularIndex n → 𝕜) : ∏ k, diagonalCharWeight C i v (pr k) (ExtendByZero₉ (LowerTriangularIndices n) (fL n) b k) = ∏ a, C.ch (i a) (v a - 1) (dU b (Fin.rev a)) := by
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single a]
  · have := Se_apply_equiv (fL n) b ⟨(a.rev, a.rev), le_rfl⟩
    have e : ((fL n ⟨(a.rev, a.rev), le_rfl⟩ : LowerTriangularIndices n) : Fin (n * n)) = finProdFinEquiv (a, a) := by simp [fL]
    rw [e] at this
    simp only [indexPair_finProdFinEquiv, diagonalCharWeight, if_true]
    congr 1
  · intro c _ hc
    simp [diagonalCharWeight, hc.symm]
  · simp
theorem prC : ∏ k, cc C i v (pr k) = ∏ a, C.gam (i a) (v a) := by
  have d0 : (dk 𝕜 : ℂ) ≠ 0 := by exact_mod_cast (dkp (𝕜 := 𝕜)).ne'
  rw [← Equiv.prod_comp finProdFinEquiv]
  simp only [indexPair_finProdFinEquiv]
  have e : ∀ p : Fin n × Fin n, cc C i v p = (if p.1 = p.2 then C.gam (i p.1) (v p.1) else 1) *
      ((if p.1 < p.2 then (dk 𝕜 : ℂ)⁻¹ else 1) * (if p.2 < p.1 then (dk 𝕜 : ℂ) else 1)) := by
    rintro ⟨a, c⟩
    rcases lt_trichotomy a c with h | h | h
    · simp [cc, h, h.ne, h.not_gt]
    · simp [cc, h]
    · simp [cc, h, h.ne', h.not_gt]
  simp only [e]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have t : ∏ p : Fin n × Fin n, (if p.2 < p.1 then (dk 𝕜 : ℂ) else 1) = ∏ p : Fin n × Fin n, (if p.1 < p.2 then (dk 𝕜 : ℂ) else 1) :=
    (Equiv.prodComm _ _).prod_comp fun p : Fin n × Fin n => if p.1 < p.2 then (dk 𝕜 : ℂ) else 1
  rw [t, ← Finset.prod_mul_distrib]
  have one : ∏ p : Fin n × Fin n, ((if p.1 < p.2 then (dk 𝕜 : ℂ)⁻¹ else 1) * (if p.1 < p.2 then (dk 𝕜 : ℂ) else 1)) = 1 :=
    Finset.prod_eq_one fun p _ => by split_ifs <;> simp [d0]
  rw [one, mul_one, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single a]
  · simp
  · intro c _ hc
    simp [hc.symm]
  · simp
end
theorem ti : IteratedTateEquation := by
  intro 𝕜 _ C n i v hv
  obtain ⟨T1, T2, T3⟩ := tensor (n * n) (mS 𝕜 (AU n)) (mS 𝕜 (LowerTriangularIndices n)) (fun k => wU C i v (pr k)) (fun k => diagonalCharWeight C i v (pr k))
    (fun k => cc C i v (pr k)) (op C i v hv)
  have mW := mprod fun k => (op C i v hv k).mw
  have mW' := mprod fun k => (op C i v hv k).mw'
  refine ⟨?_, ?_, fun Ξ => ?_⟩
  · obtain ⟨M, hM⟩ := exists_integrable_comp_Se_of_tm (fU n) mW T1
    exact ⟨M, hM.congr (ae_of_all _ fun b => by simp only [prU])⟩
  · obtain ⟨M, hM⟩ := exists_integrable_comp_Se_of_tm (fL n) mW' T2
    exact ⟨M, hM.congr (ae_of_all _ fun b => by simp only [prL])⟩
  · obtain ⟨Ξ₀, hΞ⟩ : ∃ Ξ₀ : SchwartzMap (Fin (n * n) → 𝕜) ℂ, ⇑Ξ₀ = fun u => Ξ (Q n n u) :=
      ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Q n n) Ξ, rfl⟩
    have h3 := T3 Ξ₀
    rw [← map_extendByZero (AU n) (fU n), ← map_extendByZero (LowerTriangularIndices n) (fL n)] at h3
    obtain ⟨H, hH⟩ := exists_schwartz_eq_ft true Ξ₀
    have m1 : AEStronglyMeasurable (fun y => H y * ∏ a, wU C i v (pr a) (y a)) (Measure.map (ExtendByZero₉ (AU n) (fU n)) volume) :=
      (H.continuous.measurable.mul mW).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun y => Ξ₀ y * ∏ a, diagonalCharWeight C i v (pr a) (y a)) (Measure.map (ExtendByZero₉ (LowerTriangularIndices n) (fL n)) volume) :=
      (Ξ₀.continuous.measurable.mul mW').aestronglyMeasurable
    rw [← hH, integral_map (measurable_Se _ _).aemeasurable m1, integral_map (measurable_Se _ _).aemeasurable m2, prC, hH] at h3
    simp only [prU, prL] at h3
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun b => ?_)) (h3.trans ?_)
    · have := ft_comp_Q_eq_ftM true Ξ (ExtendByZero₉ (AU n) (fU n) b)
      rw [extendByZero_eq_upperTriangularMatrix] at this
      rw [hΞ]
      exact congrArg (fun t => t * ∏ a, (C.ch (i a) (v a) (dU b a))⁻¹) this.symm
    · refine congrArg _ (integral_congr_ae (ae_of_all _ fun b => ?_))
      simp only [hΞ, SL_Q]
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
