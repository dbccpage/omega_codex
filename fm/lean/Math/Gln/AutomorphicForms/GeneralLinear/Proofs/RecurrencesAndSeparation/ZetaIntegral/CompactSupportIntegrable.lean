import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Triangular.DeterminantNearOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.Ultrametric
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.UnipotentCongruence
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceCompactIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂

theorem int_cpt {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {f : X → ℂ} (hm : Measurable f) {S : Set X} (hS : IsCompact S) (mS : MeasurableSet S)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (h0 : ∀ x ∉ S, f x = 0) : Integrable f μ := by
  have e : f = S.indicator f := by
    funext x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, h0 x h]
  rw [e]
  exact (integrable_indicator_iff mS).2 (Measure.integrableOn_of_bounded hS.measure_lt_top.ne hm.aestronglyMeasurable (.of_forall hb))

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

end GeneralLinearForms.Proofs₂.RecurrenceCompactIntegrability
