import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceEigenfunctionAdelisation
open GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms

theorem main : ConverseTheoremPreliminaries.St_base → TwistsAndSmoothing.IntegerLevelIdeleExists → ClassicalMaassForms.ClassicalCuspFunctionProperties → ClassicalMaassForms.St_ext → AdelicExtensionLaplaceEigenvalue → ClassicalMaassForms.AdelisationBoundedInvariant → ClassicalMaassForms.AdelisationContinuous → ClassicalMaassForms.ClassicalCuspidalImpliesAdelic → CuspidalEigenfunctionAdelicLift := by
  intro hb hlv hcf hext h1 h2 h3 hcu _ n N l φ τ e hM
  obtain ⟨hn, hN, hC, hI⟩ := hM
  obtain ⟨hinv, hcuR, hrot, hsc, hx⟩ := hcf n N φ hC
  obtain ⟨Φ, hX⟩ := hext n τ Set.univ N φ hN hinv
  obtain ⟨⟨M, hMi, hMv⟩, _⟩ := hlv ℚ N hN
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2 n τ e Set.univ N φ Φ hX
  have hlev := b4 M hMv
  have hcont := h3 n τ Set.univ N φ Φ M hX hI.1 hlev
  refine ⟨M, Φ, ⟨hMi, ?_, fun v hv => absurd (Set.mem_univ v) hv⟩, hMv,
    ⟨hcont, b1 hC.bdd, hcu n τ Set.univ N φ Φ hN hX hcont hcuR, b3 hsc, hlev, b2 hrot⟩, h1 n τ e Set.univ N φ Φ l hX hI, b5 hx⟩
  intro v
  rw [hMv v]
  exact ((hb.bas ℚ).nrm v _).1.2 (natCast_mem _ N)

end GeneralLinearForms.Proofs₂.LaplaceEigenfunctionAdelisation
