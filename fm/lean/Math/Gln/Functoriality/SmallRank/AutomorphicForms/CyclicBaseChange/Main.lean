import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistIndependence
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplittingCriterion
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.NonsplitLocalIdentities
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.SplitLocalIdentities
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.EulerConvergence
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitConstant
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ConjugateSelfDuality
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem bc0 (hC : ConverseTheoremClassForm) (hSS : SimpleTraceFormula.SimpleSupercuspidalProperties) (hLG : GammaComparisonOverExtensions) (hL : WeakLiftNonSplitProperties) (hArch : Arch) (hTw : TwistComponentsAgree) (hU : WeakLiftUnitarity) (hP1 : P1)
    (hWO : WeakLiftFormalProperties) (hG : Glob) (hE : LocalExponentBounds) (hBd : BdEx) (hEnt : RankinSelbergTheory.Ent) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (hSh : RankinSelbergTheory.Sha) (hPt : RankinSelbergTheory.Part)
    (hNZ : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) : BC0 := by
  have : Fact AutomorphicRepresentationsGL.CharCusp := ⟨AutomorphicRepresentationsGL.charCusp⟩
  intro k k' _ _ d s σ η C hd _ _ hu hu' hAI a ha hyp
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (2 * a.rk + 3)
  have hodd : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h3 | h3 <;> omega
  have hpm : 2 * (p / 2) + 1 = p := by omega
  have hn : a.rk ≤ p / 2 := by
    have h := hp1
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    linarith
  have hpr : (2 * (p / 2) + 1).Prime := by rw [hpm]; exact hp
  obtain ⟨St⟩ := CyclicBaseChange₃.setup_ex hG hSS C hd a hyp (N := 2 * (p / 2) + 1) (by omega)
  exact CyclicBaseChange₃.hasBaseChange_of_nice hC hG hE hU hBd AutomorphicTensorProduct.places C hd hu' (fun v w e hs => splitIn_of_completionEquiv C hd hs) a ha hpr hn St.T St.Sk
    St.hS St.hns St.hbad fun l hS' => CyclicBaseChange₃.nice_all hG hE hL hTw hWO (CyclicBaseChange₃.inductionConjSelfDual_of_wOps hWO hP1) (CyclicBaseChange₃.inductionSameInfiniteComponents_of_arch hArch hP1) hFE hSh
      hPt hEnt hNZ gamLE divLoc (AutomorphicTensorProduct.local_factor_identities_split hG hE AutomorphicTensorProduct.places) (AutomorphicTensorProduct.local_factor_identities_nonsplit hG hE) (AutomorphicTensorProduct.baseChange_datum_multipliable hG hE) (constSplit hG AutomorphicTensorProduct.places)
      (g1I hLG hG) C hd a ha hn St hAI l hS'
end BaseChangeAndInduction
