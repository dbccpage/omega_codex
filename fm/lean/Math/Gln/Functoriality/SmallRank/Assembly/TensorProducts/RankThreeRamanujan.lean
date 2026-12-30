import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnramifiedTower
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
namespace CMBaseChange
open AutomorphicTensorProduct
theorem t1 (C : Core) : TensorProductLocalParameters.T1 := fun k _ _ B X Z => finalT1 C k X Z B
theorem uniformExponent_holds (C : Core) : DelC := isobaric_tensor_product_nonunitary C.gl (t1n C.gl (finalT1 C))
theorem temperedAtGoodPlaces_holds (C : Core) : TemperedAtGoodPlaces := isobaric_tensor_product_general C.gl (uniformExponent_holds C)
theorem temperedOfUnitarySupport_holds (C : Core) : TemperedOfUnitarySupport := unitary_unramified_over_tower C (own C) (finalT1 C)
theorem del_of (C : Core) {r : ℕ} (h : TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → π.rk ≤ r → IsTemperedAlmostEverywhere₃ {π}) : TensorProductLocalParameters.Del r :=
  fun k _ _ B π u c => c.elim (h k B π u) (temperedOfUnitarySupport_holds C k B π u)
theorem e1' (C : Core) : TensorProductLocalParameters.T1 ∧ TensorProductLocalParameters.Del 3 ∧ TensorProductLocalParameters.C4k :=
  ⟨t1 C, del_of C (temperedAlmostEverywhereRankThree_of_uniformExponent C.gl (uniformExponent_holds C)), c4k C.gl (finalT1 C) (temperedAlmostEverywhereRankThree_of_uniformExponent C.gl (uniformExponent_holds C))⟩
theorem e1 : TensorProductLocalParameters.E1 := fun C _ => e1' C
end CMBaseChange
