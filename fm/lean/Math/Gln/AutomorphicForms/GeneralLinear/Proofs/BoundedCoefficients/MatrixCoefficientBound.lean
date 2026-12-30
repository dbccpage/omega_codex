import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Coefficients.Bound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.FiniteTemperedness_coef GeneralLinearForms.BoundedCoefficients

theorem main : PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → AdelicAnalysis.St_psi → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → IwahoriForms.St_vPt → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lc2 → BoundedCoefficients.St_coef := by
  intro pc pcF mat co1 co2 co4 cusp chr hpsi bas cmp levj clsp vPt lcF lc2 k _ _ _ v m δ φ₀ hφ ψ Ξ c δ0 hP hψ hΞ hc hU σ σ0
  refine core co1 co4 cusp bas cmp levj clsp vPt lcF lc2 v ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ c (fun h => Ξ h * nd h ^ σ)
    (fun h => mul_nonneg (hΞ.p.pos h) (Real.rpow_nonneg (by unfold nd; positivity) _)) hψ (fun ν y Ω a b e => ?_) hc hU
  obtain ⟨C, hC⟩ := hΞ.maj ν _ Unit (fun _ => AdaptedFunctions.lw v 1 ψ y) Ω a (δ0.trans σ0.le)
    (fun _ => zn pc pcF mat co1 co2 cusp chr hpsi m.succ_pos hψ.1 _ b) (hP ψ _ hψ b _ σ0) e
  rw [Nat.cast_one, one_mul] at hC
  exact ⟨C, hC ()⟩

end GeneralLinearForms.Proofs₂.BoundedCoefficients_coef
