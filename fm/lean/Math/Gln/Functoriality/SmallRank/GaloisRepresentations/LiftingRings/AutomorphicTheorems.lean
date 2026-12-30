import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main

namespace TameTaylorWilesSystems.M
variable (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (lo : PolarisedDeformation.K.Lo) (G : BaseChangeAndInduction.Glob)
include hU hD hJ lo G
theorem sys1 (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (gw : T.GaloisWeilCompatibility) (at' : PolarisedDeformation.K.At) : PolarisedDeformation.MinimalTaylorWilesSystem :=
  A.sys1 (T.unitaryDatumExists_of_local_transfer hU hD hJ lo) (A.autOf g gw G) at' lo G
theorem iharaAvoidanceSystems_of_galoisWeilCompatibility (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (gw : T.GaloisWeilCompatibility) (at' : PolarisedDeformation.K.At) (fl : PolarisedDeformation.K.Fl) (bc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (up : PolarisedDeformation.K.Up)
    (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) : PolarisedDeformation.IharaAvoidanceSystems :=
  A.iharaAvoidanceSystems_of_global (T.unitaryDatumExists_of_local_transfer hU hD hJ lo) (A.autOf g gw G) interpolationModPower_holds gw at' lo fl bc up S G
theorem g4 (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (gw : T.GaloisWeilCompatibility) (at' : PolarisedDeformation.K.At) (fl : PolarisedDeformation.K.Fl) (bc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (up : PolarisedDeformation.K.Up) :
    PolarisedDeformation.G4 := TameTaylorWilesSystems.g4 (T.unitaryDatumExists_of_local_transfer hU hD hJ lo) (A.autOf g gw G) interpolationModPower_holds at' lo G fl bc up
theorem iwahoriTamePrincipalCongruence₂ (fl : PolarisedDeformation.K.Fl) (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) : PolarisedDeformation.IwahoriTamePrincipalCongruence := A.iwahoriTamePrincipalCongruence_of_unitaryDatum (T.unitaryDatumExists_of_local_transfer hU hD hJ lo) fl lo S G
theorem w2 (fl : PolarisedDeformation.K.Fl) (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) : PolarisedDeformation.W2 := A.w2 (T.unitaryDatumExists_of_local_transfer hU hD hJ lo) fl lo S G
end TameTaylorWilesSystems.M
