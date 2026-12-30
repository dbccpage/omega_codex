import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Divisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.ProPMapOnLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsNonzeroWeight
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsEigenvalues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.IndexBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.QuotientGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Assembly

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
theorem c_head (rm : LefschetzNumbersIntegralSum) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (wl : CuspidalExtension.LF) (lf : LF) (s1 : S1) (fq : CanonicalFreeQuotient) : OuterCentraliserStatement :=
  have od := longOrbits_of_hypothesis rm
  have uu := commutingPairUniform_of_longOrbits rm od (independentMotionEstimate_of_iterateSizeBound ad_of iterateSizeBound_holds) s1 (k2_of fn wl s1)
  have nm := fixedRankIndexFormula_of_commutingPairUniform s1 uu
  have t1 := t1_of intersection_numbers_exist s1 uu nm
  have t2 := t2_of rm od s1 t1
  have m0 := m0_of intersection_numbers_exist s1 uu nm dp_of
  commutatorInnerPowerCentral_of_longOrbits lf od nm (fixed_rank_eq_two_mul_genus_of intersection_numbers_exist nm m0 t1 t2 (fixedFormsVanish_of_fixedRankIndexFormula intersection_numbers_exist nm m0 t1 t2 fq (w1_of dp_of)))
end ProPGrothendieck.SO.C
