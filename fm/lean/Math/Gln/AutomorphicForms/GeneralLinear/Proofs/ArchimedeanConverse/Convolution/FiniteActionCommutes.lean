import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Convolution.LebesgueMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (tr_int IGc_iff_integrable_cw continuous_weighted continuous_archPlaceEmbedding be_jI_le WeightBoundConstant vl measurableEmbedding_vl be)
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)
open GeneralLinearForms.Proofs₂.WeightedL1Norm (matrixSize_continuous zero_le_matrixSize)
open GeneralLinearForms.Proofs₂.DecayConvolution (c_nonneg cmE continuous_archConvolution norm_archConvolution_le moderateGrowth_step coefficient_archConvolution_comm tr sat)
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_const_mul gaugeCondition_congr)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {m : ℕ}

theorem cq_comp_mul_jE (K : AdelicBasicFacts) (hP : WeakEquationPermTranslateInvariance) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {S M a β ω r} {Θ : G k (m + 1) → ℂ} (h : GlobalWhittakerConditions A S M a β ω r Θ) (x : GL (Fin (m + 1)) (EE k)) :
    GlobalWhittakerConditions A S M a β ω r (fun g => Θ (g * jE x)) := by
  obtain ⟨⟨hF, C, hb⟩, hQ, hz, hS, hG, hL⟩ := h
  have hC := c_nonneg K.ht hb
  have cm : ∀ y, glInfiniteComponent y = 1 → ∀ g, Θ (g * y * jE x) = Θ (g * jE x * y) := fun y hy g => by rw [mul_assoc, cmE K.cmp hy, ← mul_assoc]
  refine ⟨⟨hF.comp (continuous_mul_const _), C * hh (jE x) ^ r, fun g => ?_⟩, fun γ g hγ => ?_, fun z g => ?_, fun u hu => ?_,
    fun τ => LineFamily₂.gg_comp_mul_right hP A τ _ Θ (hG τ) _, fun y g hy => ?_⟩
  · refine (hb _).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (hh (jE x))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ((K.ht k (m + 1)).one _).1) (((K.ht k (m + 1)).one g).2.2.2 _) r) hC
  · show Θ (rat γ * g * jE x) = Θ (g * jE x)
    rw [mul_assoc, hQ γ _ hγ]
  · show Θ (blockScalarDiagonal _ z * g * jE x) = ω z * Θ (g * jE x)
    rw [mul_assoc, hz]
  · have h := hS u hu
    refine ⟨h.1, fun y hy g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show Θ (g * finitePlaceEmbedding u y * jE x) = Θ (g * jE x)
      rw [cm _ ((K.cmp k (m + 1)).jF u y).1, h.2.1 y hy]
    · have h2 := h.2.2 ϖ hϖ i hi (g * jE x)
      unfold hecke at h2 ⊢
      simp only [cm _ ((K.cmp k (m + 1)).jF u _).1]
      exact h2
  · show Θ (g * y * jE x) = Θ (g * jE x)
    rw [cm y (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))), hL y _ hy]

theorem moderateGrowth_fourierCoeff (K : AdelicBasicFacts) (c : k) {r : ℕ} {F : G k (m + 1) → ℂ} (h : HasModerateGrowthOfOrder r F) (j : ℕ) : HasModerateGrowthOfOrder r (coF c F j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact moderateGrowth_step K.psi K.box K.avg K.ht c _ ih

theorem gaugeClass_convolution (K : AdelicBasicFacts) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry)
    (ν : Measure (GL (Fin (m + 1)) (EE k))) [SFinite ν] {r : ℕ} {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ)
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤)
    {F : G k (m + 1) → ℂ} {C : ℝ} (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (hw : GG volume (jA A τ) L F) :
    GG volume (jA A τ) L (cvE ν κ F) := by
  have nn : ∀ x : GL (Fin (m + 1)) (EE k), 0 ≤ nm x ^ r := fun x => pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) r
  have hV : Integrable (fun x => ‖κ x‖ * nm x ^ r) ν := by
    refine ⟨(hκ.norm.mul (matrixSize_continuous.pow r).measurable).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hfin
    rw [enorm_mul, enorm_norm, Real.enorm_eq_ofReal (nn x)]
  refine hC k A (m + 1) τ L _ ν (fun x g => F (g * jE x) * κ x) (fun x => |C| * 2 ^ r * (‖κ x‖ * nm x ^ r)) r inferInstance (fun x => ⟨?_, ?_⟩)
    (fun g => ?_) (fun x g => ?_) (hV.const_mul _)
  · exact gaugeCondition_congr volume _ L (gaugeCondition_const_mul volume _ L _ (LineFamily₂.gg_comp_mul_right hP A τ L F hw (jE x)) (κ x)) fun g => mul_comm _ _
  · exact (hF.comp (continuous_mul_const _)).mul continuous_const
  · exact (hF.comp (continuous_const.mul (K.cmp k (m + 1)).cont.2.1)).measurable.mul hκ
  · rw [norm_mul]
    calc _ ≤ |C| * (2 * hh g) ^ r * nm x ^ r * ‖κ x‖ := mul_le_mul_of_nonneg_right (norm_apply_mul_archimedean_le K.ht hb g x) (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring

theorem cq_cvE (K : AdelicBasicFacts) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (ν : Measure (GL (Fin (m + 1)) (EE k))) [SigmaFinite ν] {r : ℕ}
    {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ) (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤)
    {S M a β ω} {Θ : G k (m + 1) → ℂ} (h : GlobalWhittakerConditions A S M a β ω r Θ) : GlobalWhittakerConditions A S M a β ω r (cvE ν κ Θ) := by
  obtain ⟨⟨hF, C, hb⟩, hQ, hz, hS, hG, hL⟩ := h
  refine ⟨⟨continuous_archConvolution K.cmp K.ht ν hκ hfin hF hb, _, norm_archConvolution_le K.ht ν hfin hb⟩, fun γ g hγ => ?_, fun z g => ?_,
    fun u hu => sat K.cmp K.cos K.ht ν hκ hfin hF hb u _ (hS u hu), fun τ => gaugeClass_convolution K hP hC A τ _ ν hκ hfin hF hb (hG τ), fun y g hy => ?_⟩
  · unfold cvE
    congr 1; funext x
    rw [mul_assoc, hQ γ _ hγ]
  · unfold cvE
    rw [← integral_const_mul]
    congr 1; funext x
    rw [mul_assoc, hz]; ring
  · exact tr K.cmp ν κ (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))) (fun g => hL y g hy) g

theorem act_cont {n : ℕ} (μ : G k n →₀ ℂ) {F : G k n → ℂ} (hF : Continuous F) : Continuous (act μ F) := by
  unfold act Finsupp.sum
  exact continuous_finset_sum _ fun y _ => continuous_const.mul (hF.comp (continuous_mul_const y))

theorem convolution_act_comm (K : AdelicBasicFacts) (ν : Measure (GL (Fin (m + 1)) (EE k))) {r : ℕ}
    {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ) (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤)
    {F : G k (m + 1) → ℂ} {C : ℝ} (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r) (μ : G k (m + 1) →₀ ℂ) (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1) :
    cvE ν κ (act μ F) = act μ (cvE ν κ F) := by
  funext g
  have e : ∀ x, act μ F (g * jE x) * κ x = ∑ y ∈ μ.support, μ y * (F (g * y * jE x) * κ x) := fun x => by
    unfold act Finsupp.sum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mul_assoc g y, cmE K.cmp (hμ y hy), ← mul_assoc g]; ring
  show ∫ x, act μ F (g * jE x) * κ x ∂ν = μ.sum fun y c => c * ∫ x, F (g * y * jE x) * κ x ∂ν
  simp only [e]
  rw [integral_finset_sum _ fun y _ => (intg K.cmp K.ht ν hF hb (g * y) hκ hfin).const_mul _]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

end GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace
