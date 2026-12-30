import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceOnCuspForm
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.MatrixGroups
open scoped NumberField Topology ENNReal ComplexConjugate ContDiff
open MeasureTheory Filter Matrix
open AutomorphicRepresentationsGL (GA RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
open SimpleTraceFormula SimpleTraceFormula.Soft SimpleTraceFormula.TensorTestFunction
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def LgL (g : ArchimedeanGL₄ K n) : ArchimedeanEntrySpace K n →L[ℝ] ArchimedeanEntrySpace K n := LinearMap.toContinuousLinearMap
  { toFun := LeftTranslateEntries g
    map_add' := fun X Y => by
      simp only [LeftTranslateEntries]; ext <;> simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c X => by
      simp only [LeftTranslateEntries]; ext <;> simp [Finset.mul_sum, mul_left_comm] }
theorem leftMulCLM_apply (g : ArchimedeanGL₄ K n) (X : ArchimedeanEntrySpace K n) : LgL g X = LeftTranslateEntries g X := rfl
theorem continuous_leftMulCLM : Continuous (LgL (K := K) (n := n)) := by
  refine continuous_clm_apply.2 fun X => ?_
  simp only [leftMulCLM_apply, LeftTranslateEntries]
  refine Continuous.prodMk (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_)
    (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_)
  · exact continuous_finset_sum _ fun k _ => ((SymplecticTransfer.gl_entry_cont i k).comp
      ((continuous_apply w).comp continuous_fst)).mul continuous_const
  · exact continuous_finset_sum _ fun k _ => ((SymplecticTransfer.gl_entry_cont i k).comp
      ((continuous_apply w).comp continuous_snd)).mul continuous_const
variable [LG (ArchimedeanGL₄ K n)] {m : Measure (ArchimedeanGL₄ K n)} [IsTwoSidedHaarMeasure m]
theorem smI_convolution {a b : ArchimedeanGL₄ K n → ℂ} (sf : Soft K n) (cb : Continuous b) (sb : HasCompactSupport b) (ha : SmI a) :
    SmI (cv m b a) := by
  have cs := continuous_hasCompactSupport_convolution m cb sb (sf.smoothInverse _ ha).1 ha.1
  refine ⟨cs.2, ?_⟩
  obtain ⟨-, Φ, hΦ, e⟩ := ha
  have hL : Continuous fun y : ArchimedeanGL₄ K n => LgL y⁻¹ := continuous_leftMulCLM.comp continuous_inv
  refine ⟨fun X => ∫ y in tsupport b, Φ (LgL y⁻¹ X) * b y ∂m,
    contDiff_infty.2 fun k => LocalHarmonicAnalysis.NumberFieldFlath.par_smooth m sb.isCompact hL k hΦ cb, fun g => ?_⟩
  rw [cv, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport b) fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have : LeftTranslateEntries y⁻¹ (ent g) = ent (y⁻¹ * g) := Lg_ent_eq_ent_mul _ _
  show b y * a (y⁻¹ * g) = Φ (LgL y⁻¹ (ent g)) * b y
  rw [leftMulCLM_apply, this, e, mul_comm]; rfl
theorem smI_of_T4 (sf : Soft K n) {A : ArchimedeanGL₄ K n → ℂ} (h : T4 m A) : SmI A := by
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, c1, s1, c2, s2, rfl⟩ := h
  have x := continuous_hasCompactSupport_convolution m (sf.smoothInverse _ h1).1 h1.1 c1 s1
  exact smI_convolution sf x.1 x.2 (smI_convolution sf c2 s2 h2)
end UnitaryWhittaker.R.FiniteOrderFactorisation
