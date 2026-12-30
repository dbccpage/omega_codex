import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.Parseval.FixedLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.Parseval.ConvolutionApproximation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_par
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open BoundedContinuousFunction

theorem main : ConverseTheoremPreliminaries.St_base → SmoothVectors₃.AllRightTranslationProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → ConverseTheoremPreliminaries.HeckeOperatorTranspose → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → KernelsHeckeCharacters.St_ker → KernelsHeckeCharacters.KernelConvolutionProperties → KernelsHeckeCharacters.GodementBound → KernelsHeckeCharacters.St_sa2 → ConverseTheoremPreliminaries.St_hs → IwahoriForms.SymmetricEigenvectorParseval → ClassicalHecke.HeckeEigenformsSpanFiniteDim → PoincareParseval.St_par := by
  intro hb hrt slz hcm had hsa hker h1 god sa2 hhs hpa heig k _ _ _ m hm
  have fin : IsFiniteMeasure (mu0 k m) := (slz k m hm).1
  obtain ⟨U, hU⟩ := (𝓝 (1 : G k m)).exists_antitone_basis
  choose M α hM K hs hi using fun n => exists_kernel_support_subset_integral_eq_one hker (U n) (hU.mem n)
  choose e he hF using fun n => lvl hb hrt hcm had hsa h1 god sa2 hhs hpa heig hm (hM n) (K n)
  refine ⟨e, he, fun F hB => ?_⟩
  obtain ⟨cF, ⟨B, hB⟩, iF, zF⟩ := hB
  obtain ⟨F', hF'⟩ : ∃ F' : AdelicBoundedContinuous k m, ∀ g, F' g = conj (F g) :=
    ⟨ofNormedAddCommGroup (fun g => conj (F g)) (continuous_conj.comp cF) B fun g => by rw [RCLike.norm_conj]; exact hB g, fun _ => rfl⟩
  have e1 : ∀ n i, ‖∫ g, F' g * conj (e n i g) ∂mu0 k m‖ₑ = ‖∫ g, F g * e n i g ∂mu0 k m‖ₑ := fun n i => by
    simp only [hF', ← map_mul]
    rw [integral_conj, enorm_eq_nnnorm, enorm_eq_nnnorm, RCLike.nnnorm_conj]
  have e2 : ENNReal.ofReal (‖toLp 2 (mu0 k m) ℂ F'‖ ^ 2) = ∫⁻ g, ‖F g‖ₑ ^ 2 ∂mu0 k m := by
    rw [GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness.nsq, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun g => ?_
      rw [hF', RCLike.norm_conj, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · have := (F'.normComp * F'.normComp).integrable (mu0 k m)
      simp only [sq]; exact this
    · exact .of_forall fun g => by positivity
  refine ⟨fun n => by simpa only [e1, e2] using (hF n F').1, fun hc => ?_⟩
  have eF : ⇑F' = fun g => conj (F g) := funext hF'
  have c' : IsCuspidalFunction₂ F' := by
    rw [eF]
    exact ⟨fun γ g hγ => congrArg conj (iF γ g hγ), fun i hi hi' g => by rw [GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.avg_conj, hc.2 i hi hi' g, map_zero]⟩
  have z' : IsPositiveScalarInvariant F' := by rw [eF]; exact fun x g => congrArg conj (zF x g)
  choose y hy hl using fun n => (hF n F').2 c' z'
  simp only [e1] at hl
  have t1 := GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness.dc (mu0 k m) y F' ‖F'‖ (fun n => (norm_le (norm_nonneg _)).2 fun g => by
    rw [hy, ← sub_zero (cv _ _ g)]
    exact cv4 h1 (K n) (hi n) F'.continuous g 0 _ fun a b c d _ _ _ _ => by rw [sub_zero]; exact F'.norm_coe_le_norm _) (fun g => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hW : {x : G k m | dist (F' (g * x)) (F' g) < ε / 2} ∈ 𝓝 (1 : G k m) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
    obtain ⟨W, hW1, hW2⟩ := exists_nhds_one_split4 hW
    filter_upwards [hU.eventually_subset hW1] with n hn
    rw [dist_eq_norm, hy]
    refine lt_of_le_of_lt (cv4 h1 (K n) (hi n) F'.continuous g _ (ε / 2) fun a b c d ha hb hc hd => ?_) (half_lt_self hε)
    have := hW2 (hn (hs n ha)) (hn (hs n hb)) (hn (hs n hc)) (hn (hs n hd))
    rw [Set.mem_setOf_eq, dist_eq_norm] at this
    simpa only [mul_assoc] using this.le)
  have t2 : Tendsto (fun n => ENNReal.ofReal (‖toLp 2 (mu0 k m) ℂ F'‖ ^ 2 - ‖toLp 2 (mu0 k m) ℂ F' - toLp 2 (mu0 k m) ℂ (y n)‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖toLp 2 (mu0 k m) ℂ F'‖ ^ 2 - ‖toLp 2 (mu0 k m) ℂ F' - toLp 2 (mu0 k m) ℂ F'‖ ^ 2))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.sub ((tendsto_const_nhds.sub t1).norm.pow 2))
  rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, e2] at t2
  rw [← t2.liminf_eq]
  exact liminf_le_liminf (.of_forall hl)

end GeneralLinearForms.Proofs₂.PoincareParseval_par
