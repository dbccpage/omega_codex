import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PatchingTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.PointsAsLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.FramedRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalDeformation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.KhareWintenberger
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
section

namespace PolarisedDeformation
theorem patch_of (h : GreenbergWilesCohomology.GreenbergWilesInequality) : GaloisPatchingTheorem :=
  patch h D.univ D.pts D.tWb D.frm D.adEx D.taylorWilesDataExist_holds₂ (D.gen D.schur D.tWb D.adEx)
theorem khareWintenbergerGaloisForm_of_greenbergWiles (h : GreenbergWilesCohomology.LiftingObstructions) : KhareWintenbergerGaloisForm :=
  kW0 D.univ D.frm (D.rel D.schur D.tWb D.adEx C.cop h) D.tWb C.cop C.copIrr C.ptEx
end PolarisedDeformation
end
section

namespace PolarisedDeformation
theorem patchMain : GaloisPatchingTheorem := patch_of GreenbergWilesCohomology.greenberg_wiles_inequality
theorem khareWintenberger_galois_form : KhareWintenbergerGaloisForm := khareWintenbergerGaloisForm_of_greenbergWiles GreenbergWilesCohomology.obstruction_bound_odd
theorem l1_main (h : MinimalTaylorWilesSystem) (hw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) : L1 :=
  l1 patchMain h C.copIrr hw PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe
theorem l1r_of_minimalTaylorWilesSystem (h : MinimalTaylorWilesSystem) (hw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) : L1r :=
  l1r patchMain h C.copIrr hw PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe
end PolarisedDeformation
end
