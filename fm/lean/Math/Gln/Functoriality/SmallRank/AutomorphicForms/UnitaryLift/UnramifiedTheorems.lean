import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LocalTheorems
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main02
import Gln.Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.SplitCase
namespace UnitaryLift
theorem cs : UnitaryCasselmanShalikaAll := tCS iwasawaPropertiesAll_holds sphOne
theorem spherical_intertwining_factor : SphericalIntertwiningFactorAll := tMsph tFlat casselmanShalikaFamiliesAll_holds sec rat
theorem unr : UnramifiedComputationAll := tUnr unr' spherical_intertwining_factor casselmanShalikaFamiliesAll_holds
theorem lift (hS : RankinSelbergTheory.Sha) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (h2 : RankinSelbergTheory.H2) : LocalFactorsLiftProperties := tLift cs hS hF h2
end UnitaryLift
