import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.GaloisChebotarev
set_option autoImplicit false
namespace ArtinGalois.ReciprocityTheoremAssembly
structure SIn : Prop where
  Chebotarev₂ : type_of% @ArtinSoluble.ClassicalResults.chebotarev
  AbsoluteGalois_chebotarev : type_of% @ArtinSoluble.GQ.chebotarev
  chebotarev : type_of% @ArtinSoluble.chebotarev
  Place_exists_unramChar : type_of% @ArtinSoluble.Place.exists_unramChar
  Place_IsFixed_exists_qPlace : type_of% @ArtinSoluble.Place.IsFixed.exists_qPlace
  exists_mem_I_eps_eq : type_of% @ArtinSoluble.exists_mem_I_eps_eq
  Place_IsFrob_isDeep_iff : type_of% @ArtinSoluble.Place.IsFrob.isDeep_iff
end ArtinGalois.ReciprocityTheoremAssembly
