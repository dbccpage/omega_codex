import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.GradedReduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.Main
import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.LevelRelations

namespace PadicSections
namespace G

def GradedPieceKummerFacts : Prop :=
  DatumInducedCuspPrincipal → ∀ {l : ℕ} (D : SdDatum l), l.Prime → sdRes D → sdNm D → ∀ k : ℕ,
    letI : DistribMulAction (DatumQuotientGroup D) (LfM D.de k) := quotientDistribMulAction D.de k
    ∀ (L : FiniteModuleLimit (DatumQuotientGroup D) (LfM D.de k)) (N : L.I → Subgroup (DatumQuotientGroup D)) (c : L.I → ℕ),
      IsGradedLevelSystem D k (AddMonoidHom.id _) L N c →
      CuspGeneratorsFixOnlyZero (fun i => QuotientGroup.mk' (sdJ D) (D.c i)) (LfM D.de k) →
      HasTrivialInvariants (DatumQuotientGroup D) (LfM D.de k) →
      KummerCrossedHomFacts (QuotientGroup.mk' (sdJ D)) D.de D.c (LfM D.de k)

def GradedPieceAugmentationCusp : Prop :=
  ∀ {l : ℕ} (D : SdDatum l), l.Prime → sdRes D → ∀ k : ℕ,
    letI : DistribMulAction (DatumQuotientGroup D) (LfM D.de k) := quotientDistribMulAction D.de k
    ∀ (L : FiniteModuleLimit (DatumQuotientGroup D) (LfM D.de k)) (N : L.I → Subgroup (DatumQuotientGroup D)) (c : L.I → ℕ),
      IsGradedLevelSystem D k (AddMonoidHom.id _) L N c →
      ParabolicCrossedHomValuesAugmentation (QuotientGroup.mk' (sdJ D)) D.de D.c (LfM D.de k) ∧
        CuspRestrictionH1Surjective (QuotientGroup.mk' (sdJ D)) D.c (LfM D.de k)

end G
end PadicSections
