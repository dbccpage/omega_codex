import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.UnipotentDerivativeBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.PartialSeminormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.TranslatedFamilyContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound

theorem h01 : (0 : Fin 2) ≠ 1 := by decide
theorem h10 : (1 : Fin 2) ≠ 0 := by decide

abbrev nu (y : ℝ) : GL (Fin 2) ℝ := uu (single 0 1 1) (sq0 h01) y
abbrev nl (y : ℝ) : GL (Fin 2) ℝ := uu (single 1 0 1) (sq0 h10) y

theorem nN_eq (y : ℝ) : nN (fun _ : {p : Fin 2 × Fin 2 // p.1 < p.2} => y) = nu y := by
  refine LastRowIntegrationFormula.gm_eq _ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [squareZeroUnipotent_val, Matrix.one_apply, Matrix.single_apply]

theorem uni_nu (y : ℝ) : Uni (nu y) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [squareZeroUnipotent_val, Matrix.one_apply, Matrix.single_apply]

theorem unitary_longElement_two : IsUnitaryGL (wl 2 : GL (Fin 2) ℝ) := by
  unfold IsUnitaryGL
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.revPerm]

theorem bruhat (y : ℝ) (hy : y ≠ 0) (h1 : -y⁻¹ ≠ 0) :
    (wl 2 : GL (Fin 2) ℝ) * nu y = nu y⁻¹ * dg ![Units.mk0 (-y⁻¹) h1, Units.mk0 y hy] * nl y⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wl, dg, squareZeroUnipotent_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply, Fin.revPerm, Matrix.diagonal_apply, hy]

end GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
