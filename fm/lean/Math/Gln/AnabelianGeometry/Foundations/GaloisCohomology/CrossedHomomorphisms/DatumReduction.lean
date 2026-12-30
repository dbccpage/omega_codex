import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Datum
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Primitives
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Part01
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Part02
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.PrimaryLevel

namespace PadicSections
namespace G

theorem kummerCrossedHomFacts_datum_ax (hAx1 : DatumInducedCuspPrincipal) (hAx2 : DatumInducedAugmentationValues) (hAx3 : DatumInducedCuspRealization)
    {l : ℕ} (D : SdDatum l) (hl : l.Prime) (hRes : sdRes D) (hNm : sdNm D)
    (A : Type) [AddCommGroup A] [DistribMulAction (DatumQuotientGroup D) A] [TopologicalSpace A]
    (L : FiniteModuleLimit (DatumQuotientGroup D) A) (hL : L.Good) (h0 : FactorsThroughPrimaryInduced l L)
    (h1a : CuspGeneratorsFixOnlyZero (fun i => QuotientGroup.mk' (sdJ D) (D.c i)) A) (h1b : HasTrivialInvariants (DatumQuotientGroup D) A) :
    KummerCrossedHomFacts (QuotientGroup.mk' (sdJ D)) D.de D.c A :=
  kummerCrossedHomFacts_datum inverseLimitCuspPrincipal_holds inverseLimitAugmentationValues_holds inverseLimitCuspRealization_holds primaryLevelCuspPrincipal_holds primaryLevelAugmentation_holds primaryLevelCuspRealization_holds
    hAx1 hAx2 hAx3 D hl hRes hNm A L hL h0 h1a h1b

end G
end PadicSections
