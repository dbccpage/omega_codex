import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.Unimodularity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.QuotientMeasure.RightInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ConjugationScaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem index_condition_top_of_generalLinear (γ : GL (Fin m) k) : IsUnipotentFromRow m γ := fun a _ h _ => absurd h (not_le.2 a.isLt)

theorem invTranspose_one_adelic : transposeInverse₃ (1 : G k m) = 1 := Units.ext (by simp [transposeInverse₃])

theorem comp_tinv_rat_mul_of_invQ {α : Type} (F : G k m → α) (h : IsInvariantRationalUnipotentFromRow m F) (γ : GL (Fin m) k) (g : G k m) :
    F (transposeInverse₃ (rat γ * g)) = F (transposeInverse₃ g) := by
  rw [GeneralLinearForms.Proofs₂.AdelicGLUnimodular.invTranspose_map_mul, GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance.invTranspose_rational]
  exact h _ _ (index_condition_top_of_generalLinear _)

def UnfoldedSumDifference (A B : G k m → ℂ) (g : G k m) : ℂ := sumOverUnipotentCosets A g - sumOverUnipotentCosets B (transposeInverse₃ g)

variable [AdeleTopologyProperties k]

theorem measurable_tinv : Measurable (transposeInverse₃ : G k m → G k m) := GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅.measurable

theorem measure_map_comp_invTranspose (hr : St_right) (F : G k m → ℂ) (hF : Measurable F) (hq : IsInvariantRationalUnipotentFromRow m F) :
    Measure.map (fun g => F (transposeInverse₃ g)) (qm k m m) = Measure.map F (qm k m m) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map (g := fun g => F (transposeInverse₃ g)) hf (hF.comp measurable_tinv), lintegral_map hf hF]
  exact (hr k m m (fun g => f (F g)) (hf.comp hF) fun γ g hγ => by
    show f (F _) = f (F _); rw [hq γ g hγ]).2 le_rfl

theorem integral_comp_tinv (hr : St_right) (F : G k m → ℂ) (hF : Measurable F) (hq : IsInvariantRationalUnipotentFromRow m F) :
    (Integrable (fun g => F (transposeInverse₃ g)) (qm k m m) ↔ Integrable F (qm k m m)) ∧
    ∫ g, F (transposeInverse₃ g) ∂qm k m m = ∫ g, F g ∂qm k m m := by
  have h := measure_map_comp_invTranspose hr F hF hq
  have e1 : ∀ H : G k m → ℂ, Measurable H →
      (Integrable H (qm k m m) ↔ Integrable (id : ℂ → ℂ) (Measure.map H (qm k m m))) := fun H hH =>
    (integrable_map_measure aestronglyMeasurable_id hH.aemeasurable).symm
  have e2 : ∀ H : G k m → ℂ, Measurable H → ∫ g, H g ∂qm k m m = ∫ z, id z ∂Measure.map H (qm k m m) :=
    fun H hH => (integral_map hH.aemeasurable aestronglyMeasurable_id).symm
  refine ⟨?_, ?_⟩
  · rw [e1 (fun g => F (transposeInverse₃ g)) (hF.comp measurable_tinv), e1 F hF, h]
  · rw [e2 (fun g => F (transposeInverse₃ g)) (hF.comp measurable_tinv), e2 F hF, h]

theorem integrableOn_slab₂ (F : G k m → ℂ) (hF : Measurable F) (hl : Measurable (lnd : G k m → ℝ)) (σ : ℝ)
    (hi : Integrable (fun g => F g * exp ((σ : ℂ) * lnd g)) (qm k m m)) (a b : ℝ) :
    IntegrableOn F {g | lnd g ∈ Set.Icc a b} (qm k m m) := by
  have hc : ∀ g : G k m, g ∈ {g : G k m | lnd g ∈ Set.Icc a b} →
      ‖F g‖ ≤ ‖F g * exp ((σ : ℂ) * lnd g)‖ * Real.exp (|σ| * (|a| + |b|)) := by
    intro g hg
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc, ← Real.exp_add]
    have h2 : |lnd g| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, hg.1],
      by linarith [le_abs_self b, abs_nonneg a, hg.2]⟩
    have h1 : -(σ * lnd g) ≤ |σ| * (|a| + |b|) := by
      have := neg_le_abs (σ * lnd g)
      rw [abs_mul] at this
      exact le_trans this (mul_le_mul_of_nonneg_left h2 (abs_nonneg σ))
    calc ‖F g‖ = ‖F g‖ * Real.exp (σ * lnd g + -(σ * lnd g)) := by
          rw [add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := by gcongr
  exact Integrable.mono' ((hi.norm.mul_const _).restrict) hF.aestronglyMeasurable
    ((ae_restrict_iff' (hl measurableSet_Icc)).2 (Filter.Eventually.of_forall hc))

end GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables
