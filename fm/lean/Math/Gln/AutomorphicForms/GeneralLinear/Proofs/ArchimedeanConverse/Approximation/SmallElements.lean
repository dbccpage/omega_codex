import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.SmallElementExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology nonZeroDivisors NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmallElementsIntegralOffPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem norm_le (a : k) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ w : InfinitePlace k, w a ≤ ε) : ‖mixedEmbedding k a‖ ≤ ε := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hε).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg hε).2 fun w => ?_)
  · rw [← mixedEmbedding.normAtPlace_apply_of_isReal w.2, mixedEmbedding.normAtPlace_apply]; exact h _
  · rw [← mixedEmbedding.normAtPlace_apply_of_isComplex w.2, mixedEmbedding.normAtPlace_apply]; exact h _

theorem main : AdelicAnalysis.St_bas → ExistsSmallIntegralOffPlace := by
  intro bas k _ _ u ε hε
  obtain ⟨a, a0, hw, hv⟩ := pure u ε hε
  refine ⟨a, a0, ?_, fun v hvu => ?_⟩
  · rw [((bas k).alg a).1]
    exact norm_le a ε hε.le fun w => (hw w).le
  · rw [GeneralLinearForms.ArchimedeanConverse.cv, ((bas k).alg a).2.1 v, ((bas k).nrm v _).1, HeightOneSpectrum.mem_adicCompletionIntegers]
    have := hv v hvu
    rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this

end GeneralLinearForms.Proofs₂.SmallElementsIntegralOffPlace
