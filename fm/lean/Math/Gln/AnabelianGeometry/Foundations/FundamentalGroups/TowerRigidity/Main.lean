import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayersPreserved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.KummerStep
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.CanonicalClassFixed
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.FiniteOrder
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.PrimeOrder

namespace PadicSections.G

theorem genRig : TowerCentraliserRigidity :=
  genRig_of_steps ⟨genRigKeep, genRigCof,
    genRigLayer_of genRigFun kummerLayerAutTrivialOnTorsion_holds (genRigOne_of genRigOneF1 genRigOneF2 genRigOneF3)⟩

end PadicSections.G
