import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.ProjectionExpansion
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
namespace TraceProjectionExpansion
theorem p_sa (s : L2Setting K n c) (τ : Cusp K (Fin n)) (x y : s.π.E) : ⟪s.p τ x, y⟫_ℂ = ⟪x, s.p τ y⟫_ℂ := by
  have := ContinuousLinearMap.adjoint_inner_left (s.p τ) y x
  rwa [← ContinuousLinearMap.star_eq_adjoint, UpperFieldFiniteness.p_star] at this
theorem cuspidal_projections_complete_orthogonal (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) :
    IsCompleteOrthogonalProjections (fun τ : Cusp K (Fin n) => if Triv c τ then s.p τ else 0) := by
  obtain ⟨-, -, b3, b4, b5, b6, -⟩ := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc
  refine ⟨fun τ => ?_, fun τ => ?_, fun τ τ' q => ?_, fun y hy => ?_⟩
  · by_cases t : Triv c τ
    · simp only [if_pos t]; exact UpperFieldFiniteness.p_star s τ
    · simp [t]
  · by_cases t : Triv c τ
    · simp only [if_pos t]; exact UpperFieldFiniteness.p_sq s τ
    · simp [t]
  · by_cases t : Triv c τ
    · by_cases t' : Triv c τ'
      · simp only [if_pos t, if_pos t']
        have o := b6 _ _ ((b3 _).2 ⟨τ, t, rfl⟩) ((b3 _).2 ⟨τ', t', rfl⟩) fun e => q (b4 τ τ' t t' e)
        refine ContinuousLinearMap.ext fun y => ?_
        show s.p τ (s.p τ' y) = 0
        have hz := UpperFieldFiniteness.p_mem' s τ' y
        have a := UpperFieldFiniteness.p_mem' s τ (s.p τ' y)
        have e2 : ⟪s.p τ (s.p τ' y), s.p τ (s.p τ' y)⟫_ℂ = 0 := by
          rw [p_sa, UpperFieldFiniteness.p_id s a]
          exact (Submodule.mem_orthogonal _ _).1 (o a) _ hz
        exact inner_self_eq_zero.1 e2
      · simp [t']
    · simp [t]
  · have T0 := SimpleTraceFormula.TensorProductTrace.vanish s.π b5 (W := ⊤) ⟨by simp, fun _ _ _ => trivial⟩ ((innerSL ℂ y).smulRight y)
      (fun Z hZ _ x hx => ?_) y trivial
    · have : ⟪y, y⟫_ℂ • y = 0 := T0
      rcases smul_eq_zero.1 this with h | h
      · exact inner_self_eq_zero.1 h
      · exact h
    · obtain ⟨τ, t, rfl⟩ := (b3 Z).1 hZ
      have h0 := hy τ
      simp only [if_pos t] at h0
      have : ⟪y, x⟫_ℂ = 0 := by
        rw [← UpperFieldFiniteness.p_id s hx, ← p_sa, h0, inner_zero_left]
      show ⟪y, x⟫_ℂ • y = 0
      rw [this, zero_smul]
end TraceProjectionExpansion
theorem trace_cuspidal_expansion : TraceCuspidalExpansion := by
  intro K _ _ n c s hn hc T x hT
  obtain ⟨t, h1, h2, h3⟩ := (TraceProjectionExpansion.cuspidal_projections_complete_orthogonal hn hc s).exp hT
  refine ⟨t, fun τ q => ?_, fun τ q => ?_, h2, h3⟩
  · have := h1 τ
    simpa only [if_pos q] using this
  · have := h1 τ
    simp only [if_neg q, zero_mul, mul_zero] at this
    exact (traceCalculus_holds _).1 _ _ _ this Side.tr_zero
end UnitaryWhittaker.R
