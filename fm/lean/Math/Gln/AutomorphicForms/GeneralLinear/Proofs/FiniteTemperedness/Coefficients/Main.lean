import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Coefficients.Bound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis

theorem main : PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → AdelicAnalysis.St_psi → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → IwahoriForms.St_vPt → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lc2 → FiniteTemperedness.St_coef := by
  intro pc pcF mat co1 co2 co4 cusp chr hpsi bas cmp levj clsp vPt lcF lc2 k _ _ _ v m φ₀ hφ ψ Ξ c hP hψ hΞ hc hU ε ε0
  have σ0 : 0 < ε / (2 * m + 1) := by positivity
  refine core co1 co4 cusp bas cmp levj clsp vPt lcF lc2 v ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ c (fun h => Ξ h * AdaptedFunctions.sz h ^ ε)
    (fun h => mul_nonneg (hΞ.pos h) (Real.rpow_nonneg (zero_le_one.trans (HarishChandraFunction_xi.sz1 h)) _)) hψ (fun ν y Ω a b e => ?_) hc hU
  obtain ⟨C, hC⟩ := hΞ.maj ν _ Unit (fun _ => AdaptedFunctions.lw v 1 ψ y) Ω a σ0.le
    (fun _ => zn pc pcF mat co1 co2 cusp chr hpsi m.succ_pos hψ.1 _ b) (hP ψ _ hψ b _ σ0) e
  refine ⟨|C|, fun h => (hC () h).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have z1 := HarishChandraFunction_xi.sz1 (n := m + 1) h
  have s1 : AdaptedFunctions.sz (n := m + 1) h ^ (2 * m * ((1 : ℕ) : ℝ) * (ε / (2 * m + 1))) ≤ AdaptedFunctions.sz (n := m + 1) h ^ ε := by
    refine Real.rpow_le_rpow_of_exponent_le z1 ?_
    rw [Nat.cast_one, mul_one, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  exact mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left s1 (hΞ.pos h)) (mul_nonneg (hΞ.pos h) (Real.rpow_nonneg (zero_le_one.trans z1) _)) (abs_nonneg C)

end GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
