import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ChebotarevWeilReciprocity
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.FiniteLevel
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.Divisibility
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.FromApproximation
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.Main

namespace PadicSections
namespace G

theorem blockM_of_cheb (h : ChebotarevFiniteFieldSplit.ChebotarevTwoPoints) : BlockM :=
  blockM_of (WeilReciprocityCoreAssembly.chebotarevWeilReciprocityCore_of_cheb h)

theorem blockT_of_open (hAp : FixedFieldApproximation) (h6 : DegreeCompCongrOverFields) : BlockT :=
  blockT_of infinitelyManyPrimesDvdCardSubOne_holds primePowersDvdDegrees_holds (proRWitnessOverFields_of_ap hAp) h6 sylowEquivariantHomOfInputs_holds normalizerHomOfSylowHom_holds

end G
end PadicSections
