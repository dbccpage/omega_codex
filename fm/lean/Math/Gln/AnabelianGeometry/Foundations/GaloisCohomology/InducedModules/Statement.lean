import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.PrimaryLevelStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

namespace PadicSections
namespace G

def DatumInducedCuspPrincipal : Prop :=
  ∀ (l : ℕ) (D : SdDatum l), l.Prime → sdRes D → sdNm D →
    PrimaryInducedCuspPrincipal l (fun i => QuotientGroup.mk' (sdJ D) (D.c i))

def DatumInducedAugmentationValues : Prop :=
  ∀ (l : ℕ) (D : SdDatum l), l.Prime → sdRes D →
    PrimaryInducedAugmentationValues l (QuotientGroup.mk' (sdJ D)) D.de D.c

def DatumInducedCuspRealization : Prop :=
  ∀ (l : ℕ) (D : SdDatum l), l.Prime → sdRes D →
    PrimaryInducedCuspRealization l (QuotientGroup.mk' (sdJ D)) D.c

end G
end PadicSections
