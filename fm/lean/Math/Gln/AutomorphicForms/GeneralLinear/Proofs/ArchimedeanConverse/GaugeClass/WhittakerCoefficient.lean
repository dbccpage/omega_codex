import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.ModerateGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.TranslationStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.PlaceSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeClassWhittakerCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_const_mul gaugeCondition_congr)
open GeneralLinearForms.Proofs₂.LineFamily₂ (gg_comp_mul_right_of_commute)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem gaugeClass_leftTranslate (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (w : G k n → ℂ) (hw : GG volume (jA A τ) L w) (h : G k n) :
    GG volume (jA A τ) L fun g => w (h * g) := by
  obtain ⟨⟨r, hr⟩, hF⟩ := hw
  have e : ∀ g x, w (h * (g * jA A τ x)) = w (h * g * jA A τ x) := fun g x => by rw [mul_assoc]
  refine ⟨⟨r, fun g => ?_⟩, fun i k₀ hk a Ψ g => ?_⟩
  · simp only [e]; exact hr (h * g)
  · simp only [e]; exact hF i k₀ hk a Ψ (h * g)

variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem gaugeClass_step (K : AdelicBasicFacts) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (c : k) (p r : ℕ) (φ : G k n → ℂ)
    (h : HasModerateGrowthOfOrder r φ) (hg : GG volume (jA A τ) L φ) : GG volume (jA A τ) L (step c p φ) := by
  have hψ := ps_of K.psi k
  obtain ⟨C, hb⟩ := h.2
  have Av := K.avg k (Fin p)
  haveI := Av.prob
  have H := K.ht k n
  have p0 : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans (H.one x).1
  have cV : Continuous fun x : Fin p → Ad k => |C| * hh (RankinSelbergDefinitions.col p x : G k n) ^ r :=
    continuous_const.mul ((H.cont.comp (GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_col p)).pow r)
  have iV : Integrable (fun x : Fin p → Ad k => |C| * hh (RankinSelbergDefinitions.col p x : G k n) ^ r) ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) := by
    have := (Av.int (fun x => ((|C| * hh (RankinSelbergDefinitions.col p x : G k n) ^ r : ℝ) : ℂ)) (continuous_ofReal.comp cV)).re
    simpa only [RCLike.re_eq_complex_re, ofReal_re, IntegrableOn] using this
  have X := hC k A n τ L (Fin p → Ad k) ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k))
    (fun x g => φ (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap k _ c * lastEntry x))) (fun x => |C| * hh (RankinSelbergDefinitions.col p x : G k n) ^ r) r inferInstance
    (fun x => ⟨gaugeCondition_congr volume _ L (gaugeCondition_const_mul volume _ L _ (gaugeClass_leftTranslate A τ L φ hg (RankinSelbergDefinitions.col p x)) (conj (psi (algebraMap k _ c * lastEntry x)))) fun g => mul_comm _ _,
      (h.1.comp (continuous_const.mul continuous_id)).mul continuous_const⟩)
    (fun g => ((GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_int K.psi c p φ h.1).comp (Continuous.prodMk_right g)).measurable) (fun x g => ?_) iV
  · exact X
  · rw [norm_mul, RCLike.norm_conj, hψ.nrm, mul_one, mul_assoc, ← mul_pow]
    calc _ ≤ C * hh (RankinSelbergDefinitions.col p x * g) ^ r := hb _
      _ ≤ |C| * (hh (RankinSelbergDefinitions.col p x : G k n) * hh g) ^ r :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (p0 _) ((H.one _).2.2.2 g) r) (pow_nonneg (p0 _) _) (abs_nonneg _)

theorem mg_and_gg_coF (K : AdelicBasicFacts) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (c : k) (r : ℕ) (φ : G k n → ℂ)
    (h : HasModerateGrowthOfOrder r φ) (hg : GG volume (jA A τ) L φ) (j : ℕ) : HasModerateGrowthOfOrder r (coF c φ j) ∧ GG volume (jA A τ) L (coF c φ j) := by
  induction j with
  | zero => exact ⟨h, hg⟩
  | succ j ih => exact ⟨GeneralLinearForms.Proofs₂.FourierCoefficientModerateGrowth.moderateGrowth_step₂ K.box K.psi K.avg K.ht c _ r _ ih.1, gaugeClass_step K hC A τ L c _ r _ ih.1 ih.2⟩

theorem gaugeClass_act_of_moderateGrowth (K : AdelicBasicFacts) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry)
    (μ : G k n →₀ ℂ) (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1) {r : ℕ} {F : G k n → ℂ} (hm : HasModerateGrowthOfOrder r F) (hw : GG volume (jA A τ) L F) :
    GG volume (jA A τ) L (act μ F) := by
  let _ : MeasurableSpace μ.support := ⊤
  have ht := K.ht k n
  obtain ⟨hF, C, hb⟩ := hm
  have p : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans (ht.one x).1
  have C0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 1)
    exact nonneg_of_mul_nonneg_left this (pow_pos (zero_lt_one.trans_le (ht.one 1).1) r)
  have H := hC k A n τ L μ.support Measure.count (fun y g => μ y.1 * F (g * y.1)) (fun y => ‖μ y.1‖ * (C * hh y.1 ^ r)) r inferInstance
    (fun y => ⟨gaugeCondition_const_mul volume _ L _ (gg_comp_mul_right_of_commute A τ L F hw y.1 (GeneralLinearForms.Proofs₂.FactorizationKernelMean.comm_at K.cmp A (by
      show A.gI τ (glInfiniteComponent y.1) = 1
      rw [hμ y.1 y.2, map_one]))) _, continuous_const.mul (hF.comp (continuous_mul_const _))⟩)
    (fun g => measurable_from_top) (fun y g => ?_) (Integrable.of_finite)
  · refine gaugeCondition_congr volume _ L H fun g => ?_
    rw [integral_count]
    unfold act Finsupp.sum
    exact (Finset.sum_coe_sort μ.support fun y => μ y * F (g * y)).symm
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb _).trans ?_) (norm_nonneg _)
    rw [mul_assoc, ← mul_pow, mul_comm (hh y.1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p _) ((ht.one g).2.2.2 _) r) C0

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → GodementJacquet.St_ht → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.FourierCoefficientSlowlyIncreasing → GodementJacquetEquationOfIntegral → GodementJacquetEquationOfWhittaker :=
  fun _ K _ _ _ _ hC k _ _ _ _ A n r τ L Θ hm hg =>
    ⟨(mg_and_gg_coF K hC A τ L 1 r Θ hm hg _).2, fun μ hμ => gaugeClass_act_of_moderateGrowth K hC A τ L μ hμ hm hg⟩

end GeneralLinearForms.Proofs₂.GaugeClassWhittakerCoefficient
