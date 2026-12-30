import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.CoefficientSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Congruences

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting
namespace T

theorem autOf0 (hG : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGl : BaseChangeAndInduction.Glob) : AutomorphyLifting.T.AutOf0 :=
  IntegralAutomorphicCongruence.autOf0' hG hF hU hJ hPs hL hGl

theorem out0_of_glob (_hGl : BaseChangeAndInduction.Glob) : AutomorphyLifting.T.Out0 := by
  intro l a _ K _ ι 𝒢 wt 𝒟 Q J η x w hxg hA hx
  exact ⟨fun P hgd hap hov => IntegralAutomorphicCongruence.sph_out 𝒢 𝒟 x hxg hA hx hgd hap hov,
    fun hw hJc => IntegralAutomorphicCongruence.iso_q 𝒢 𝒟 x hxg hA hx hw hJc⟩

theorem congB0 (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) : AutomorphyLifting.T.CongB0 := IntegralAutomorphicCongruence.congB0_of_formsFreeBaseChange hFm

end T
end AutomorphyLifting
