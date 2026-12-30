import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LipschitzBounds.PointwiseLimits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionLipschitzBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.GodementJacquet.LipschitzBoundLimit

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → GodementJacquet.TranslationLipschitzSquareNorm → LaplaceEigenfunctionEnergyEstimate → LaplaceEigenfunctionApproximation → EigenfunctionTranslateLipschitzBound := by
  intro hslz hlip0 hen hapx n C hn
  obtain ⟨A, hA, hen⟩ := hen n C hn
  obtain ⟨c, δ₀, hc, hδ, hl⟩ := hlip0 n hn
  refine ⟨c * A, δ₀, mul_nonneg hc hA, hδ, ?_⟩
  intro k _ _ _ _ τ e φ l δ h hφ hrot hinf hex hδ' hh
  haveI := (hslz k n hn).1
  obtain ⟨u, B, hu, hlim⟩ := hapx k n τ e φ l hφ hrot hinf
  have hcont : ∀ i, Continuous (u i) := fun i => continuous_of_hasBoundedAutomorphicDerivatives (hu i).1
  have h1 := lim hcont (fun i g => (hu i).2.2.2 g) hlim
  have h2 := lim (u := fun i g => u i (g * infinitePlaceEmbedding _ e h) - u i g) (φ := fun g => φ (g * infinitePlaceEmbedding _ e h) - φ g) (B := B + B)
    (fun i => ((hcont i).comp (continuous_mul_const _)).sub (hcont i))
    (fun i g => (norm_sub_le _ _).trans (add_le_add ((hu i).2.2.2 _) ((hu i).2.2.2 _)))
    (fun g => (hlim _).sub (hlim g))
  have h3 : ∀ i, n2 (fun g => u i (g * infinitePlaceEmbedding _ e h) - u i g) ≤ c * A * δ ^ 2 * n2 (u i) := fun i =>
    (hl k τ e (u i) (A * n2 (u i)) δ h (hu i).1
      (fun p => hen k τ e (u i) l (hu i).1 (hu i).2.1 (hu i).2.2.1 hex p) hδ' hh).trans_eq (by ring)
  exact le_of_tendsto_of_tendsto' h2 (h1.const_mul _) h3

end GeneralLinearForms.Proofs₂.EigenfunctionLipschitzBound
