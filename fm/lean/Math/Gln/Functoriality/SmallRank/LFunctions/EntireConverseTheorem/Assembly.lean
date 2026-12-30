import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MellinInversion
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
open Complex MeasureTheory
noncomputable section
namespace CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem converseTheoremEntire_of_automorphy (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (I : AutomorphicTensorProduct.In) (h1 : UnitaryConverseTheorem.Cp.ExistsRamifiedLocalData) (h2 : LocalFamilyOfDatum) (h3 : ClassE) (h4 : Aut) : ConverseTheoremEntire := by
  intro k _ n S t φ ω 𝒲 x₀ hn hne uh loc fam nice
  let D : Dat k n := ⟨S, t, φ, ω, 𝒲, x₀, hn, hne, uh, loc, fam, nice⟩
  have L : D.L := fun u => (h1 hS k n (by omega) hn u (D.t u) (lch D.ω u) (D.f u) (BaseChangeAndInduction.CuspFormLocalComponents₂.continuous_localChar _ _)).some
  obtain ⟨Ψ, hΨ⟩ := h4 I k n D L
  have hP := (h2 I k n D).1
  obtain ⟨l, ρ, R, H, hH⟩ := UnitaryConverseTheorem.existsCuspidalRealisation UnitaryConverseTheorem.tSpec k S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) hP Ψ hΨ
  obtain ⟨z, hz⟩ := UnitaryConverseTheorem.heckeRelationsLocalMaps k S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) hP l ρ R H hH
  exact h3 I k n D ⟨l, ρ, z, fun i => ⟨0, rfl, R.cen i⟩, hz⟩
end CyclicBaseChange.C.CogdellPiatetskiShapiroConverse
