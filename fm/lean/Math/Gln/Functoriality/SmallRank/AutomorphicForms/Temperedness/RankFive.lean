import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.UnipotentTypes
import Gln.Functoriality.SmallRank.Assembly.TensorProducts.SymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.InertPlaces
import Gln.Functoriality.SmallRank.LFunctions.Asai.Main
namespace CMBaseChange
open AutomorphicTensorProduct
theorem temperedAlmostEverywhereRankFive_holds (C : Core) : TemperedAlmostEverywhereRankFive := temperedAlmostEverywhereRankFive_of_asai C.gl fl (t1n C.gl (finalT1 C)) (uniformExponent_holds C) asH
theorem ramanujan_almost_all_rank_le_five (C : Core) : TensorProductLocalParameters.Del 5 := del_of C (temperedAlmostEverywhereRankFive_holds C)
theorem ramanujan_finite_places_rank_le_five (C : Core) (t : ParahoricTensorTransfer) : TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary →
    (π.rk ≤ 5 ∨ ∃ v, ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (localComponentClass π.f v), Ex c 0) → ∀ v, TensorProductLocalParameters.TpF π v :=
  fun k _ _ B π u h => t4F C t k B π u (ramanujan_almost_all_rank_le_five C k B π u h)
end CMBaseChange
