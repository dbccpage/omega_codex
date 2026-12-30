import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.PlaceByPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.CompactSupportZetaIntegrals

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (haar)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_modulus₄)
open GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas (boundedOnStrips_integral_mul_exp)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι]

def InvertibleMatrixTuples : Set (ι → Mx n 𝕜) := {X | ∀ i, IsUnit (of (X i))}
def ll (X : ι → Mx n 𝕜) : ℝ := ∑ i, Real.log (md (of (X i)).det)

theorem isOpen_invertibleMatrixTuples : IsOpen (InvertibleMatrixTuples : Set (ι → Mx n 𝕜)) := by
  have : (InvertibleMatrixTuples : Set (ι → Mx n 𝕜)) = ⋂ i, (fun X : ι → Mx n 𝕜 => X i) ⁻¹' {x | IsUnit (of x)} := by ext X; simp [InvertibleMatrixTuples]
  rw [this]
  exact isOpen_iInter_of_finite fun i => open_u.preimage (continuous_apply i)

theorem continuousOn_MM_empty (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) : ContinuousOn (MM m ∅) (InvertibleMatrixTuples : Set (ι → Mx n 𝕜)) := by
  have hc : ContinuousOn (fun X : ι → Mx n 𝕜 => m (fun i => uu (X i))) InvertibleMatrixTuples :=
    hm.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_uu.comp (continuous_apply i).continuousOn fun X hX => hX i)
  refine hc.congr fun X hX => ?_
  have hX' : ∀ i, IsUnit (of (X i)) := hX
  simp [MM, hX']

theorem continuousOn_ll : ContinuousOn (ll : (ι → Mx n 𝕜) → ℝ) InvertibleMatrixTuples := by
  unfold ll
  refine continuousOn_finsetSum _ fun i _ => ?_
  refine ContinuousOn.log ((continuous_modulus₄.comp (GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_det.comp (continuous_apply i))).continuousOn) fun X hX => ?_
  have h : (of (X i)).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (hX i)).ne_zero
  simp [md, h]

theorem measurable_ll [MeasurableSpace 𝕜] [BorelSpace 𝕜] : Measurable (ll : (ι → Mx n 𝕜) → ℝ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  unfold ll
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Real.measurable_log.comp (continuous_modulus₄.comp (GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_det.comp (continuous_apply i))).measurable

theorem zeta_integrand_eq_prod_mul_exp [MeasurableSpace 𝕜] (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (X : ι → Mx n 𝕜) :
    ZIi Ψ m s X = (∏ i, Ψ i (X i)) * MM m ∅ X * exp ((s - ((n : ℂ) + 1) / 2) * ll X) := by
  unfold ZIi
  congr 1
  · congr 1
    by_cases h : ∀ i, IsUnit (of (X i))
    · rw [dif_pos h, MM, if_pos h]
      congr 1; funext i; simp [matrix_unit_eq_unit _ (h i)]
    · rw [dif_neg h, MM, if_neg h]
  · unfold ll mp
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]

theorem bdd (Ψ : ι → Mx n 𝕜 → ℂ) (hΨ : ∀ i, Cpt (Ψ i)) (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) :
    ∃ B : ℝ, ∀ X : ι → Mx n 𝕜, (∏ i, Ψ i (X i)) ≠ 0 → |ll X| ≤ B ∧ ‖MM m ∅ X‖ ≤ B := by
  have hK : IsCompact (Set.pi univ fun i => tsupport (Ψ i)) := isCompact_univ_pi fun i => (hΨ i).2.1
  have hKU : (Set.pi univ fun i => tsupport (Ψ i)) ⊆ InvertibleMatrixTuples := fun X hX i => (hΨ i).2.2 (hX i (mem_univ i))
  obtain ⟨B1, h1⟩ := hK.exists_bound_of_continuousOn (continuousOn_ll.mono hKU)
  obtain ⟨B2, h2⟩ := hK.exists_bound_of_continuousOn ((continuousOn_MM_empty m hm).mono hKU)
  refine ⟨max B1 B2, fun X hX => ?_⟩
  have hXK : X ∈ Set.pi univ fun i => tsupport (Ψ i) := fun i _ =>
    subset_tsupport _ fun h0 => hX (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  exact ⟨(h1 X hXK).trans (le_max_left _ _), (h2 X hXK).trans (le_max_right _ _)⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem prod_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : ι → Mx n 𝕜 → ℂ) (hΨ : ∀ i, Cpt (Ψ i)) :
    Integrable (fun X : ι → Mx n 𝕜 => ∏ i, Ψ i (X i)) (Measure.pi fun _ : ι => muM μ n n) := by
  have := haar (n := n) μ
  exact Integrable.fintype_prod fun i => (hΨ i).1.integrable_of_hasCompactSupport (hΨ i).2.1

theorem F_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : ι → Mx n 𝕜 → ℂ) (hΨ : ∀ i, Cpt (Ψ i)) (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) (z : ℂ) :
    Integrable (fun X : ι → Mx n 𝕜 => (∏ i, Ψ i (X i)) * MM m ∅ X * exp (z * ll X)) (Measure.pi fun _ : ι => muM μ n n) := by
  have h1 := prod_int μ Ψ hΨ
  obtain ⟨B, hB⟩ := bdd Ψ hΨ m hm
  have hme : Measurable fun X : ι → Mx n 𝕜 => exp (z * ll X) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_ll))
  refine (h1.norm.mul_const (B * Real.exp (|z.re| * B))).mono'
    ((h1.aestronglyMeasurable.mul (measurable_MM m hm ∅).aestronglyMeasurable).mul hme.aestronglyMeasurable) (Eventually.of_forall fun X => ?_)
  by_cases hX : (∏ i, Ψ i (X i)) = 0
  · simp [hX]
  obtain ⟨b1, b2⟩ := hB X hX
  rw [norm_mul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ‖exp (z * ll X)‖ ≤ Real.exp (|z.re| * B) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (z * (ll X : ℂ)).re = z.re * ll X := by simp
    rw [this]
    calc z.re * ll X ≤ |z.re * ll X| := le_abs_self _
      _ = |z.re| * |ll X| := abs_mul _ _
      _ ≤ |z.re| * B := mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
  exact mul_le_mul b2 e (norm_nonneg _) ((norm_nonneg _).trans b2)

theorem part1 (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : ι → Mx n 𝕜 → ℂ) (hΨ : ∀ i, Cpt (Ψ i)) (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) :
    Differentiable ℂ (ArchimedeanZetaIntegral₃ μ Ψ m) := by
  obtain ⟨B, hB⟩ := bdd Ψ hΨ m hm
  have h := (boundedOnStrips_integral_mul_exp (Measure.pi fun _ : ι => muM μ n n) _ (F_int μ Ψ hΨ m hm (-(((n : ℂ) + 1) / 2))) ll measurable_ll B (fun X hX => by
    refine (hB X fun h0 => hX ?_).1
    simp [h0])).1
  convert h using 1
  funext s
  unfold ArchimedeanZetaIntegral₃
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [zeta_integrand_eq_prod_mul_exp]
  rw [mul_assoc _ (exp _) (exp _), ← Complex.exp_add]
  congr 2
  ring

end GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport
