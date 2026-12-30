import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace DoubleSmoothingCuspForm
theorem test {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {m : Measure X} {f : X → ℂ} (hf : LocallyIntegrable f m) (h : ∀ β : X → ℂ, Continuous β → HasCompactSupport β → ∫ x, β x * f x ∂m = 0) : f =ᵐ[m] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hf fun C hC => ?_
  obtain ⟨b, e, -, s, r⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ hC hC.isClosed.isGδ isClosed_empty (Set.disjoint_empty _)
  have c : ∀ j : ℕ, Continuous fun x => ((b x ^ (j + 1) : ℝ) : ℂ) := fun j => by fun_prop
  have t : Tendsto (fun j : ℕ => ∫ x, ((b x ^ (j + 1) : ℝ) : ℂ) * f x ∂m) atTop (𝓝 (∫ x, C.indicator f x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖b x • f x‖) (fun j => (c j).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (hf.integrable_smul_left_of_hasCompactSupport b.continuous s).norm (fun j => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [norm_mul, norm_smul, Complex.norm_real, norm_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_of_le_one (norm_nonneg _) ?_ j.succ_ne_zero) (norm_nonneg _)
      rw [Real.norm_of_nonneg (r x).1]; exact (r x).2
    · by_cases hx : x ∈ C
      · have : b x = 1 := by rwa [e] at hx
        simp [this, hx]
      · have : b x < 1 := (r x).2.lt_of_ne (by rwa [e] at hx)
        have := ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_lt_one (r x).1 this).comp (tendsto_add_atTop_nat 1))).mul_const (f x)
        simpa [hx, Function.comp_def] using this
  rw [← integral_indicator hC.measurableSet]
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun j => (h _ (c j) ?_).symm)
  exact s.comp_left (g := fun t : ℝ => ((t ^ (j + 1) : ℝ) : ℂ)) (by simp)
end DoubleSmoothingCuspForm

open GeneralLinearForms.MultOne in
theorem double_smoothing_cusp_form (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) (h7 : CuspidalSmoothing n η) : St_bd n η := by
  intro f hf f0
  obtain ⟨β, hβ, F1⟩ : ∃ β, IsContinuousCompactSupport₄ β ∧ rightConvolution₆ β f 1 ≠ 0 := by
    by_contra! q
    exact f0 (DoubleSmoothingCuspForm.test (h3.1 f hf.1).1 fun β a b => by simpa only [rightConvolution₆, one_mul] using q β ⟨a, b⟩)
  obtain ⟨Fc, Fu, Fl, -⟩ := h7 f β hf hβ
  obtain ⟨u, hu⟩ := exists_u hn hη
  have E := s_ClassicalMaassForms_St_Etw k n u
  obtain ⟨V, hV, nz⟩ := s_KernelsHeckeCharacters_St_nz k n _ 1 ((E _).1 Fc) (mul_ne_zero F1 (chi_ne u 1))
  obtain ⟨M, α, -, hα, sα⟩ := s_KernelsHeckeCharacters_St_ker k n V hV
  obtain ⟨C, hC⟩ := s_KernelsHeckeCharacters_godementBound k n M α hn hα
  have hβ' : IsContinuousCompactSupport₄ fun y => (α y : ℂ) * chi u y :=
    ⟨(Complex.continuous_ofReal.comp hα.cont).mul (chi_cont u), (hα.cpt.comp_left (g := Complex.ofReal) rfl).mul_right⟩
  refine ⟨β, _, hβ, hβ', ?_⟩
  generalize rightConvolution₆ β f = F at *
  obtain ⟨c, cu, l, -⟩ := h7 F _ Fl hβ'
  have e : tw u (rightConvolution₆ (fun y => (α y : ℂ) * chi u y) F) = cv α (tw u F) := funext fun g => by
    simp only [tw_apply, rightConvolution₆, cv, chi_mul, ← integral_mul_const]
    exact congrArg _ (funext fun y => by ring)
  have fin : ∫⁻ g, ‖tw u F g‖ₑ ∂mu0 k n ≠ ∞ := fun t => by
    have := h2.1
    have i := (Fl.1.2.2.2.integrable one_le_two).2
    have := (slice_measure_integration k n hn).1
    simp only [← ofReal_norm_eq_enorm, (E F).2.1] at t
    simp only [HasFiniteIntegral, ← ofReal_norm_eq_enorm, m1, lintegral_smul_measure, t, smul_eq_mul] at i
    rw [ENNReal.mul_top (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at i
    exact i.ne rfl
  refine (adelicAnalysis_cusp_holds k n _).2 c cu (fun z => ⟨_, l.1.2.2.1 z⟩) ⟨(ENNReal.ofReal C * ∫⁻ g, ‖tw u F g‖ₑ ∂mu0 k n).toReal, fun g => ?_⟩ fun z => nz M α hα sα ?_
  · rw [← (E _).2.1, e, ← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) (hC _ ((E _).1 Fc) ((E _).2.2.2.2.1 Fu) (hu _ Fl.1.2.2.1) g)
  · rw [← e, z]
    simp [cv, tw_apply]
end GeneralLinearForms.Spectrum
