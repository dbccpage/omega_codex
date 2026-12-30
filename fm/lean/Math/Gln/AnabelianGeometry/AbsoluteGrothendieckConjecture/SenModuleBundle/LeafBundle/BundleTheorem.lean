import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Bundle

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem senModule_leafTheorem_of_bundle (hB : senModuleBundleExists) : senModuleLeafTheorem := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW hD hT L Y hTB D
  obtain ⟨C, C', -, -, -, N, hN⟩ := hB p Cp G S hW L Y D
  exact ⟨C, C', N, hN, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.top_LB p Cp G S hW hD hT L Y hTB N⟩

theorem LCp_of (hB : senModuleBundleExists) : senModuleLeafTheoremCp := by
  intro p _ hp3 L Y D
  obtain ⟨hN, -, -, -⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.witness_main (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p) hp3 1 le_rfl
  obtain ⟨C, C', -, -, -, N, hR⟩ := hB p ℂ_[p] (padicInertiaSubgroup p) (AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p) hN L Y D
  exact ⟨C, C', N, hR, AbsoluteGrothendieck.PadicGaloisTowers.Top.leafBundleDecomposes_rankOneTateTwistBase p hp3 L Y N⟩

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂
