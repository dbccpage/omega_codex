import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.WeakAdditive
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Level

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_sa → EigenvectorFromZeros.WeakApproximationDivisible := by
  intro kit hs k _ _ S M ε ρ hε
  have B := kit.bas k
  obtain ⟨c, h0, -, hc⟩ := EigenvectorLevel.eps S (fun u => ‖pv u M.val‖) fun u => norm_pos_iff.2 fun e => by
    have h2 : pv u M.val * pv u M.inv = 1 := by rw [← map_mul, M.val_inv, map_one]
    rw [e, zero_mul] at h2; exact zero_ne_one h2
  obtain ⟨η, h1, h2⟩ := GeneralLinearForms.Proofs₂.AdelicWeakApproximation.weak_approximation_infinite_small_at_finite B hs S ρ ε c hε h0
  exact ⟨η, by rw [(B.alg η).1, norm_sub_rev]; exact h1, fun u hu => by rw [(B.alg η).2.1]; exact ((h2 u hu).le).trans (hc u hu)⟩

end GeneralLinearForms.Proofs₂.EigenvectorApproximation
