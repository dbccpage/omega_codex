import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.Linearisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.CocycleValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.Telescoping
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.GoodChart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.HenselCorrection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.Thickening
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.Arcs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.BlockFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DeterminantDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.IdealDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.BorderedRegularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.CocycleValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.TraceCompatibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.FormInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.PartialCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.Main

namespace ProPGrothendieck.SurfaceGroupOuterActions
theorem ld_of_an_of_rp : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → FamilyLeadingTerms := fun an rp => B.ld an rp B.lk B.ck (B.gc an rp B.lk B.ck)
theorem repDeformation_id : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → IntegralFamilyIdentityPrinciple := fun an rp => B.id_of an rp B.ek B.lk B.ck (B.gc an rp B.lk B.ck)
theorem ar_of_rp_of_co_of_ld : FamiliesDerivationsFromGenerators → GoodPointsDenseInCone → FamilyLeadingTerms → RankAtLeastThreeRepresentation := fun rp co ld => B.ar rp co ld B.ek B.lk (B.hr B.lk)
theorem familyThickening_of : FamiliesDerivationsFromGenerators → FamilyThickening := fun rp => B.th rp B.ek B.lk (B.hr B.lk)
theorem yf_of_rp : FamiliesDerivationsFromGenerators → TriangularFamily := fun rp => B.yf rp B.ek B.lk
theorem cu_of_rp : FamiliesDerivationsFromGenerators → DerivationCupProduct := fun _ => B.cu B.ck B.cc
theorem unboundedOrbitRank_of_triangularFamily : LogarithmConvergenceBounds → WordsAreLogarithmCombinations → FamiliesDerivationsFromGenerators → RankAtLeastThreeRepresentation → IntegralFamilyIdentityPrinciple → FamilyThickening → TriangularFamily → UnboundedOrbitRank := fun an li rp ar id th yf => B.go an li rp ar id th yf B.ek (B.dc an)
theorem repDeformation_kf : LogarithmConvergenceBounds → WordsAreLogarithmCombinations → FamiliesDerivationsFromGenerators → InducedOperatorExists → DerivationCupProduct → InducedOperatorFirstStatement := fun an li rp op cu => B.kf an rp op cu B.ck (B.ka an B.cc) (B.kb an li (B.dc an)) (B.dc an)
end ProPGrothendieck.SurfaceGroupOuterActions
