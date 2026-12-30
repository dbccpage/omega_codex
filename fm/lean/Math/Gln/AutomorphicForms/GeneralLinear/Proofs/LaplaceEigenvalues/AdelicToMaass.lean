import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicToMaassCuspForm
open GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms

theorem main : ConverseTheoremPreliminaries.St_base → InvariantFunctionNonzeroAtPositiveDet → CongruenceSubgroupConjugateIntoLevel → ClassicalFunctionInvariance → ClassicalFunctionCuspidality → SymmetrisationIsCuspidal → SymmetrisationInfinitesimalCharacter → St_back := by
  intro hb h0 hcj h1 h2 hsC hsI _ n τ e F M l hn hc hzi hlev hrot hinf
  have hCu : IsCuspidalFunction₂ F := (hb.cusp ℚ n F).1 hc
  have hQ : IsInvariantRationalUnipotentFromRow n F := hCu.1
  obtain ⟨y, x₀, hy, hx, hne⟩ := h0 n τ e F hn hQ hc.ne
  obtain ⟨N, hN, hC⟩ := hcj n M y
  obtain ⟨a1, a2, a3, a4⟩ := h1 n τ e F M y N hQ hzi hlev hrot hy hC
  have hcu := h2 n τ e F M y N hN hc.cont hCu hlev hy hC
  obtain ⟨C, hC'⟩ := hc.bdd
  have hP : Psi N (fun x : GL (Fin n) ℝ => F (infinitePlaceEmbedding _ e x * y)) := ⟨a1, ⟨C, fun g => hC' _⟩, a2, a3, hcu, ⟨x₀, hx, hne⟩⟩
  exact ⟨N, sy _, hn, hN, hsC n N _ hn hP, hsI n _ l (a4 l hinf)⟩

end GeneralLinearForms.Proofs₂.AdelicToMaassCuspForm
