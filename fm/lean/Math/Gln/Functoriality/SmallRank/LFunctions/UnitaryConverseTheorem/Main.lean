import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.RamifiedWhittakerFunctions
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Convergence
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Unfolding
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MellinInversion
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.SpectralExpansion
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.Automorphy
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
open Complex MeasureTheory
noncomputable section
namespace SolubleTowers.UnitaryConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem converseTheoremUnitary_of_local (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (I : AutomorphicTensorProduct.In) (h1 : UnitaryConverseTheorem.Cp.ExistsRamifiedLocalData) (h2 : ConverseDatumLocalFamily) (h3 : ClassE) (h4 : Aut) : SolubleTowers.Cv.CogdellPiatetskiShapiroConverseUnitary := by
  intro k _ n S t φ ω 𝒲 x₀ hn hne uh loc fam nice
  let D : Dat k n := ⟨S, t, φ, ω, 𝒲, x₀, hn, hne, uh, loc, fam, nice⟩
  have L : D.L := fun u => (h1 hS k n (by omega) hn u (D.t u) (lch D.ω u) (D.f u) (BaseChangeAndInduction.CuspFormLocalComponents₂.continuous_localChar _ _)).some
  obtain ⟨Ψ, hΨ⟩ := h4 I k n D L
  have hP := (h2 I k n D).1
  obtain ⟨l, ρ, R, H, hH⟩ := UnitaryConverseTheorem.existsCuspidalRealisation UnitaryConverseTheorem.tSpec k S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) hP Ψ hΨ
  obtain ⟨z, hz⟩ := UnitaryConverseTheorem.heckeRelationsLocalMaps k S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) hP l ρ R H hH
  obtain ⟨A, a1, a2⟩ := h3 I k n D ⟨l, ρ, z, fun i => ⟨0, rfl, R.cen i⟩, hz⟩
  exact ⟨A, a1, fun v hv => (a2 v hv).1⟩
end SolubleTowers.UnitaryConverse
theorem SolubleTowers.Cv.converseTheoremUnitary_of_simpleSupercuspidal (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (I : AutomorphicTensorProduct.In) : SolubleTowers.Cv.CogdellPiatetskiShapiroConverseUnitary :=
  have g := SolubleTowers.UnitaryConverse.whittakerGaugeReduction_holds SolubleTowers.UnitaryConverse.converseDatumLocalFamily_holds
  SolubleTowers.UnitaryConverse.converseTheoremUnitary_of_local hS I UnitaryConverseTheorem.Cp.locS SolubleTowers.UnitaryConverse.converseDatumLocalFamily_holds SolubleTowers.UnitaryConverse.classE (SolubleTowers.UnitaryConverse.tAut SolubleTowers.UnitaryConverse.converseDatumLocalFamily_holds g UnitaryConverseTheorem.Cp.conv
    (SolubleTowers.UnitaryConverse.tUV SolubleTowers.UnitaryConverse.converseDatumLocalFamily_holds g UnitaryConverseTheorem.Cp.conv (UnitaryConverseTheorem.Cp.unfoldingOfConvergence UnitaryConverseTheorem.Cp.conv) UnitaryConverseTheorem.Cp.mellinInversion_holds UnitaryConverseTheorem.Cp.spec
      (SolubleTowers.UnitaryConverse.tEul hS SolubleTowers.UnitaryConverse.converseDatumLocalFamily_holds g (UnitaryConverseTheorem.Cp.unfoldingOfConvergence UnitaryConverseTheorem.Cp.conv))))
