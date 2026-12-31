import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.Nonvanishing
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals
namespace LocalCoefficients
theorem rankinSelbergFunEqRank_one_one : RankinSelbergFunEqRank 1 1 := GlobalHeckeLFunctions.fe (Loc.tate11 ClassFieldsTheory.deligne41)
theorem rankinSelbergEntireRank_one_one : RankinSelbergEntireRank 1 1 := GlobalHeckeLFunctions.mw1 (Loc.tate11 ClassFieldsTheory.deligne41)
theorem rankinSelberg_poles_rank_one : RankinSelbergPolesRank 1 := GlobalHeckeLFunctions.mw2 (Loc.tate11 ClassFieldsTheory.deligne41)
theorem rankinSelbergBddStripsRank_one_one : RankinSelbergBddStripsRank 1 1 := GlobalHeckeLFunctions.gs (Loc.tate11 ClassFieldsTheory.deligne41)
theorem partialSymExtSquareNonvanishing_1 : ShahidiNonvanishingRank 1 := GlobalHeckeLFunctions.sh
theorem exists_JF_rankOne (K : SymmetricPowerDeduction.TotallyRealSubfield) (π π' : AutomorphicRepresentationsGL.Cusp K.K (Fin 1)) : ∃ P Pd ε, AutomorphicRepresentationsGL.AreRankinSelbergLocalFactors π π' P Pd ε := by
  have g (π : AutomorphicRepresentationsGL.Cusp K.K (Fin 1)) (v ψ) : AutomorphicRepresentationsGL.Generic (π.loc v) ψ := by
    obtain ⟨χ, -, i⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one (locF_holds _ _ π v).1.1
    exact ⟨_, (Loc.mem_whittaker_iff_eq_wf (x := WeilDeligneTheory.pt K v) (AutomorphicRepresentationsGL.Lc.RIso.symm i)).2 ⟨1, rfl⟩, fun e => mul_ne_zero one_ne_zero (Units.ne_zero _) (congrFun e 1)⟩
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (WeilDeligneTheory.pt K v) 1 1 (π.loc v) (π'.loc v) _ one_pos one_pos (locF_holds _ _ π v).1.1
    (locF_holds _ _ π' v).1.1 (wlf.psi.std _).2 (g π v _) (g π' v _)
  exact ⟨P, Pd, ε, h⟩
end LocalCoefficients
