import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BandIntegrals.GrowthDecayProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionSelfAdjointBand
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem int_prod {μ ν : Measure (G k m)} [IsFiniteMeasure μ] [SFinite ν] {S : Set (G k m)}
    (hS : MeasurableSet S) (hμS : ∀ᵐ g ∂μ, g ∈ S) (f : G k m → ℝ) (hf : Integrable f ν)
    (Φ : G k m × G k m → ℂ) (hΦ : Continuous Φ) (C : ℝ)
    (hb : ∀ g ∈ S, ∀ y, ‖Φ (g, y)‖ ≤ C * ‖f y‖) : Integrable Φ (μ.prod ν) := by
  have hae : ∀ᵐ z ∂μ.prod ν, z ∈ Prod.fst ⁻¹' S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.preimage measurable_fst)).2
      (hμS.mono fun g hg => Eventually.of_forall fun _ => hg)
  refine Integrable.mono' ((integrable_const C).mul_prod hf.norm) hΦ.aestronglyMeasurable ?_
  filter_upwards [hae] with z hz
  exact hb z.1 hz z.2

end GeneralLinearForms.GodementJacquet.ConvolutionSelfAdjointBand
