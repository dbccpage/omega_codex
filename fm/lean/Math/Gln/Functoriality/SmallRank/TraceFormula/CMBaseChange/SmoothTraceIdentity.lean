import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceOnCuspForm
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.Side
theorem side : SmoothSpectralSide := by
  intro K _ _ n c s hn hc ι _ w A hw sA τ hτ
  have sf := soft K n
  have cc : Continuous A ∧ HasCompactSupport A := ⟨(sf.smoothInverse A sA).1, sA.1⟩
  refine ⟨fun f lf h y hy => ?_, fun f f' a H => prop sf hn hc s hw cc τ hτ H,
    fun D U I f₀ hU ht => tr4 sf hn hc s hw cc τ hτ D U I f₀ hU ht⟩
  rcases h with ⟨i, h⟩ | ⟨x, hx, h⟩
  · exact testFunction_apply_eq_zero_of_local_eq_zero sf hn hc s hw cc τ hτ lf i h hy
  · exact testFunction_apply_eq_zero_of_not_spherical sf hn hc s hw cc τ hτ lf hx h hy
end UnitaryWhittaker.R
