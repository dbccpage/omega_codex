import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def MatrixIwasawaMeasureFormula : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → ∀ n ν (P : Subgroup (GL (Fin n) K)) (lam : Measure (Mx n K)) [IsFiniteMeasureOnCompacts lam], IsHaarProbabilityOn (Kp n) ν →
  lam ≠ 0 → (∀ y t, Uni y → y * dg t ∈ P) → (∀ᵐ x ∂lam, ∃ p ∈ P, p.val = of x) →
  (∀ p ∈ P, lam.map (fun x => of.symm (p.val * of x)) = ENNReal.ofReal (‖p.val.det‖⁻¹ ^ n) • lam ∧
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ lam.map (fun x => of.symm (of x * p.val)) = c • lam) →
  ∃ c : ℝ, 0 < c ∧ (lam.prod ν).map (fun x => of.symm (of x.1 * x.2.val)) = ENNReal.ofReal c • muM μ n n

end GeneralLinearForms.GodementJacquet
