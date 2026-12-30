import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Convolution.FiniteActionCommutes
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PlaceChoice.AwayFromPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (tr_int IGc_iff_integrable_cw continuous_weighted continuous_archPlaceEmbedding be_jI_le WeightBoundConstant vl measurableEmbedding_vl be)
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)
open GeneralLinearForms.Proofs₂.WeightedL1Norm (matrixSize_continuous zero_le_matrixSize)
open GeneralLinearForms.Proofs₂.DecayConvolution (coefficient_archConvolution_comm)
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_const_mul gaugeCondition_congr)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

theorem body (K : AdelicBasicFacts) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m r : ℕ) (S : Finset (Pl k)) M a β ω (Θ : G k (m + 1) → ℂ) (h : GlobalWhittakerConditions A S M a β ω r Θ) :
    (∀ τ x₀, GlobalWhittakerConditions A S M a β ω r fun g : G k (m + 1) => Θ (g * jA A τ x₀)) ∧ (∀ g : G k (m + 1), ∃ C : ℝ, ∀ τ x, ‖co 1 0 Θ (g * jA A τ x)‖ ≤ C * bn x ^ r) ∧
    ∀ τ (κ₁ : GL (Fin (m + 1)) ℝ → ℂ), Measurable κ₁ → IGc volume (fun x => κ₁ x * (bn x ^ r : ℝ)) → GlobalWhittakerConditions A S M a β ω r (ArchimedeanConverse.cJ A τ κ₁ Θ) ∧
      (∀ g, co 1 0 (ArchimedeanConverse.cJ A τ κ₁ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ₁ x) ∧
      ∀ μ : G k (m + 1) →₀ ℂ, (∀ y ∈ μ.support, glInfiniteComponent y = 1) → ArchimedeanConverse.cJ A τ κ₁ (act μ Θ) = act μ (ArchimedeanConverse.cJ A τ κ₁ Θ) := by
  have hco := moderateGrowth_fourierCoeff K (1 : k) h.1 (m + 1 - 1 - 0)
  refine ⟨fun τ x₀ => cq_comp_mul_jE K hP A h (A.infinitePlaceEmbedding₃ τ x₀), fun g => ?_, fun τ κ₁ hκ hI => ?_⟩
  · obtain ⟨_, C, hb⟩ := hco
    refine ⟨|C| * (2 * hh g) ^ r * WeightBoundConstant (n := m + 1) A ^ r, fun τ x => (norm_apply_mul_archimedean_le K.ht hb g (A.infinitePlaceEmbedding₃ τ x)).trans ?_⟩
    have h1 := ((K.ht k (m + 1)).one g).1
    have hA : 0 ≤ |C| * (2 * hh g) ^ r := mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
    calc |C| * (2 * hh g) ^ r * nm (A.infinitePlaceEmbedding₃ τ x) ^ r ≤ |C| * (2 * hh g) ^ r * (WeightBoundConstant (n := m + 1) A * bn x) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_matrixSize _) (norm_realEmbed_le A τ x) r) hA
      _ = _ := by rw [mul_pow]; ring
  · have := sf (n := m + 1) A τ
    have hk := measurable_ka A τ hκ
    have hf := fin A τ r hκ hI
    obtain ⟨hF, C, hb⟩ := id h.1
    refine ⟨by rw [← archConvolution_eq_placeConvolution A τ K.cmp hκ hF]; exact cq_cvE K hP hC A _ hk hf h, fun g => ?_, fun μ hμ => ?_⟩
    · rw [← archConvolution_eq_placeConvolution A τ K.cmp hκ hF]
      have e := congrFun (coefficient_archConvolution_comm K.cmp K.psi K.box K.avg K.ht (nuT A τ) (1 : k) hk hf h.1 (m + 1 - 1 - 0)).2 g
      rw [archConvolution_eq_placeConvolution A τ K.cmp hκ hco.1] at e
      exact e
    · rw [← archConvolution_eq_placeConvolution A τ K.cmp hκ hF, ← archConvolution_eq_placeConvolution A τ K.cmp hκ (act_cont μ hF)]
      exact convolution_act_comm K _ hk hf hF hb μ hμ

theorem cq_const_mul {n : ℕ} (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {S M a β ω r} {Θ : G k n → ℂ} (h : GlobalWhittakerConditions A S M a β ω r Θ) (c : ℂ) : GlobalWhittakerConditions A S M a β ω r (fun g => c * Θ g) := by
  obtain ⟨⟨hF, C, hb⟩, hQ, hz, hS, hG, hL⟩ := h
  refine ⟨⟨continuous_const.mul hF, ‖c‖ * C, fun g => ?_⟩, fun γ g hγ => ?_, fun z g => ?_, fun u hu => ?_, fun τ => gaugeCondition_const_mul volume _ _ _ (hG τ) c, fun y g hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb g) (norm_nonneg _)
  · show c * Θ _ = c * Θ g
    rw [hQ γ g hγ]
  · show c * Θ _ = ω z * (c * Θ g)
    rw [hz]; ring
  · exact ConverseSetsOfPlaces.sat_mul u (fun _ => c) Θ (fun _ _ => rfl) _ (hS u hu)
  · show c * Θ _ = c * Θ g
    rw [hL y g hy]

theorem zero (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (r : ℕ) (S : Finset (Pl k)) M a β ω (Θ : G k 0 → ℂ) (h : GlobalWhittakerConditions A S M a β ω r Θ) :
    (∀ τ x₀, GlobalWhittakerConditions A S M a β ω r fun g : G k 0 => Θ (g * jA A τ x₀)) ∧ (∀ g : G k 0, ∃ C : ℝ, ∀ τ x, ‖co 1 0 Θ (g * jA A τ x)‖ ≤ C * bn x ^ r) ∧
    ∀ τ (κ₁ : GL (Fin 0) ℝ → ℂ), Measurable κ₁ → IGc volume (fun x => κ₁ x * (bn x ^ r : ℝ)) → GlobalWhittakerConditions A S M a β ω r (ArchimedeanConverse.cJ A τ κ₁ Θ) ∧
      (∀ g, co 1 0 (ArchimedeanConverse.cJ A τ κ₁ Θ) g = GeneralLinearIntegral volume fun x => co 1 0 Θ (g * jA A τ x) * κ₁ x) ∧
      ∀ μ : G k 0 →₀ ℂ, (∀ y ∈ μ.support, glInfiniteComponent y = 1) → ArchimedeanConverse.cJ A τ κ₁ (act μ Θ) = act μ (ArchimedeanConverse.cJ A τ κ₁ Θ) := by
  have ss : ∀ x y : G k 0, x = y := fun x y => Units.ext (Subsingleton.elim _ _)
  have cj : ∀ τ κ₁ (F : G k 0 → ℂ), ArchimedeanConverse.cJ A τ κ₁ F = fun g => GeneralLinearIntegral volume κ₁ * F g := fun τ κ₁ F => by
    funext g
    unfold ArchimedeanConverse.cJ
    rw [← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1; funext x
    rw [ss (g * jA A τ x) g, mul_comm]
  refine ⟨fun τ x₀ => ?_, fun g => ⟨‖Θ g‖, fun τ x => ?_⟩, fun τ κ₁ _ _ => ⟨?_, fun g => rfl, fun μ _ => ?_⟩⟩
  · have : (fun g : G k 0 => Θ (g * jA A τ x₀)) = Θ := funext fun g => by rw [ss (g * jA A τ x₀) g]
    rw [this]; exact h
  · rw [ss (g * jA A τ x) g]
    show ‖Θ g‖ ≤ _
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one x))
  · rw [cj]; exact cq_const_mul A h _
  · rw [cj, cj]
    funext g
    unfold act Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → GodementJacquet.St_ht → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.FourierCoefficientSlowlyIncreasing → EisensteinSums.MirabolicCoefficientProperties → EigenvectorFromZeros.IntegrableKernelConvolution → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → ArchimedeanConverse.GodementJacquetEquationOfIntegral → ArchimedeanConverse.StabilityUnderRealConvolution := by
  intro _ K _ _ _ _ _ _ hP hC k _ _ _ _ A n r
  refine ⟨r, ?_⟩
  cases n with
  | zero => exact zero A r
  | succ m => exact body K hP hC A m r

end GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace
