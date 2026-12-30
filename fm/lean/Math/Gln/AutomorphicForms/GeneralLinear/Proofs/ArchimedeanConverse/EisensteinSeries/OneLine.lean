import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.DeterminantTwist
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.EisensteinSeries.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.CoefficientCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinVerticalLines
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (sd_vol)
open GeneralLinearForms.Proofs₂.EisensteinSections (gaugeCondition_congr)
open GeneralLinearForms.Proofs₂.FiniteSeriesCharacterTriviality (modulus_mul₉)
open GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine (moderateGrowth_mono₂)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem secC (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hm : ReductionTheory.St_mat) : EisensteinSums.BigCellSectionContinuous := by
  have h1 := GeneralLinearForms.Proofs₂.BigCellUniqueness.main
  have h2 := GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined.main hb hc hl hm h1
  exact GeneralLinearForms.Proofs₂.EisensteinSectionContinuity.main hb hc hl hm h1 h2 (GeneralLinearForms.Proofs₂.EisensteinSectionLevel.main hb hc hl hm h1 h2) (GeneralLinearForms.Proofs₂.SectionContinuityFromLevel.main hc)

theorem cl_eis [IsTotallyReal k] [AdeleTopologyProperties k] (ht : GodementJacquet.St_ht) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i l : ℕ) (f : G k (i + l) → ℂ) (L : List CharacterEntry)
    (τ : k →+* ℂ) (hf : GG volume (jA A τ) L f) (cf : Continuous f) (U : RationalParabolicCosets k i l → ℝ) (r' : ℕ) (hU : Summable U)
    (hb : ∀ γ g, ‖f (rat γ.out * g)‖ ≤ U γ * hh g ^ r') : GG volume (jA A τ) L (eis f) := by
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have : Countable (Matrix (Fin (i + l)) (Fin (i + l)) k) := inferInstanceAs (Countable (Fin (i + l) → Fin (i + l) → k))
  have : Countable (GL (Fin (i + l)) k) := Units.val_injective.countable
  have : Countable (RationalParabolicCosets k i l) := Quotient.countable
  let _ : MeasurableSpace (RationalParabolicCosets k i l) := ⊤
  have U0 : ∀ γ, 0 ≤ U γ := fun γ => by
    have h1 := (norm_nonneg _).trans (hb γ 1)
    exact (mul_nonneg_iff_of_pos_right (pow_pos (zero_lt_one.trans_le ((ht k (i + l)).one 1).1) r')).1 h1
  have h := hC k A (i + l) τ L (RationalParabolicCosets k i l) Measure.count (fun γ g => f (rat γ.out * g)) U r' inferInstance
    (fun γ => ⟨(hP ℝ volume sd_vol _ _ (jA A τ) L f hf).2.2.1 (rat γ.out), cf.comp (continuous_const.mul continuous_id)⟩)
    (fun g => measurable_from_top) hb (integrable_count_iff.2 (by simpa [abs_of_nonneg (U0 _)] using hU))
  refine gaugeCondition_congr volume _ _ h fun g => ?_
  have hi : Integrable (fun γ : RationalParabolicCosets k i l => f (rat γ.out * g)) Measure.count :=
    integrable_count_iff.2 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => hb γ g) (hU.mul_right _))
  rw [integral_countable hi]
  unfold eis
  congr 1; funext γ
  simp [Measure.real]

theorem oneLine [IsTotallyReal k] [AdeleTopologyProperties k] (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hm : ReductionTheory.St_mat) (ht : GodementJacquet.St_ht) (hM : EisensteinSums.EisensteinSumMajorant)
    (hY : EisensteinSums.RightLineFamilyIsEisensteinSum) (hP : WeakEquationPermTranslateInvariance) (hC : GodementJacquetEquationOfIntegral) (hG : InducingSectionGodementJacquet) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i l n : ℕ) (hn : n = i + l) (S : Finset (Pl k)) a b
    (Φ : G k i → ℂ) (Φ' : G k l → ℂ) β β' (ω ω' : (Ad k)ˣ → ℂ) (hA0 : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (hne : S.Nonempty)
    (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hA : HasLocalGodementJacquetData A S a β Φ) (hA' : HasLocalGodementJacquetData A S b β' Φ') (hω : ∀ t g, Φ (blockScalarDiagonal i t * g) = ω t * Φ g)
    (hω' : ∀ t g, Φ' (blockScalarDiagonal l t * g) = ω' t * Φ' g) :
    ∃ (M : (Ad k)ˣ) (ε₀ : ℝ) (Wf : ℂ → GL (Fin n) (EE k) → ℂ) (R₀ : ℕ), IsModulus₂ S M ∧ WhittakerFamilyData ε₀ Wf ∧ ∀ R : ℕ, R₀ ≤ R → ∃ (C : ℝ) (r : ℕ)
      (E : ℂ → G k n → ℂ) (cc : ℂ → ℂ), VerticalLineFamilyData (n := n) 1 S a b l ω ω' M ε₀ Wf R C r E cc ∧ ∀ z : ℂ, z.re = R → SatisfiesConcatGodementJacquet A β β' z (E z) := by
  subst hn
  obtain ⟨M, b₀, ε₀, R₀, e3, _, wf, H⟩ := hY k i l 1 S a b Φ Φ' ω ω' hne hU hA.1 hA'.1 hω hω'
  obtain ⟨r₁, m1⟩ := hA.1.mg
  obtain ⟨r₂, m2⟩ := hA'.1.mg
  have m1' := moderateGrowth_mono₂ ht (le_max_left r₁ r₂) m1
  have m2' := moderateGrowth_mono₂ ht (le_max_right r₁ r₂) m2
  obtain ⟨R₁, H1⟩ := hM k i l S M b₀ Φ Φ' _ e3.toSecD m1' m2' hA.1.inv hA'.1.inv
  refine ⟨M ^ 2, ε₀, _, max R₀ R₁, by rw [pow_two]; exact modulus_mul₉ e3.md e3.md, wf, fun R hR => ?_⟩
  obtain ⟨C, r, V, _, _, L⟩ := H R ((le_max_left _ _).trans hR)
  obtain ⟨U, r', sU, bU⟩ := H1 R ((le_max_right _ _).trans hR)
  refine ⟨C, r, _, _, L, fun z hz τ => cl_eis ht hP hC A i l _ _ τ (hG k A i l S M b₀ Φ Φ' β β' z hA0 e3 _ m1' m2' hA.2 hA'.2 τ) ?_ U r' sU
    fun γ g => bU γ g z hz⟩
  exact (secC hb hc hl hm k i l S M b₀ Φ Φ' e3.toSecD).comp (continuous_const.prodMk continuous_id)

end GeneralLinearForms.Proofs₂.EisensteinVerticalLines
