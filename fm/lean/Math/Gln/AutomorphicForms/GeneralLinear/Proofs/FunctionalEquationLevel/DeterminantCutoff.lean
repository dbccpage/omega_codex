import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.Nonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.ShellFactorIntegrable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelDeterminantCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.FunctionalEquationLevel

theorem cut_zero {k : Type} [Field k] [NumberField k] (Bs : AdeleComponentProperties k) (v : Pl k) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (e : ℤ)
    (he : R ^ n < q v ^ (-e)) : restrictToDetValuation e (TruncatedTraceCharacter₂ v n R) = fun _ => 0 := by
  funext x
  unfold restrictToDetValuation
  split_ifs with h
  · unfold TruncatedTraceCharacter₂
    split_ifs with h2
    · exfalso
      have h3 := ((Bs.nrm v (of x).det).2.1 e).1 h
      have h4 := GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart.det_bd Bs (of x) hR (fun a b =>
        ((norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)).trans h2)
      rw [h3] at h4
      linarith
    · rfl
  · rfl

end GeneralLinearForms.Proofs₂.LevelDeterminantCutoff
