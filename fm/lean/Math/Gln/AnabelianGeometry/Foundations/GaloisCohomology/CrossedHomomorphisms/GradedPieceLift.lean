import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.GradedPieceStatements

namespace PadicSections
namespace G

def GradedPieceAugmentationCuspViaIso : Prop :=
  ∀ {l : ℕ} (D D' : SdDatum l), l.Prime → sdRes D → ∀ (al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D') (k : ℕ),
    letI : DistribMulAction (DatumQuotientGroup D') (LfM D'.de k) := quotientDistribMulAction D'.de k
    ∀ (L : FiniteModuleLimit (DatumQuotientGroup D') (LfM D'.de k)) (N : L.I → Subgroup (DatumQuotientGroup D')) (c : L.I → ℕ),
      IsGradedLevelSystem D' k (AddMonoidHom.id _) L N c →
      ParabolicCrossedHomValuesAugmentation (al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (sdJ D))) D.de D.c (LfM D'.de k) ∧
        CuspRestrictionH1Surjective (al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (sdJ D))) D.c (LfM D'.de k)

def AbelianModPrimeAugmentationCusp : Prop :=
  ∀ {l : ℕ} (D : SdDatum l), l.Prime → sdRes D →
    letI : DistribMulAction (DatumQuotientGroup D) (GradedPieceMod D.de 0 l) := GradedPieceMod_act D.de 0 l
    ∀ (L : FiniteModuleLimit (DatumQuotientGroup D) (GradedPieceMod D.de 0 l)) (N : L.I → Subgroup (DatumQuotientGroup D)),
      IsGradedLevelSystem D 0 (QuotientAddGroup.mk' (GradedPieceMultiples D.de 0 l)) L N (fun _ => 1) →
      ParabolicCrossedHomValuesAugmentation (QuotientGroup.mk' (sdJ D)) D.de D.c (GradedPieceMod D.de 0 l) ∧
        CuspRestrictionH1Surjective (QuotientGroup.mk' (sdJ D)) D.c (GradedPieceMod D.de 0 l)

def AbelianModPrimeAugmentationCuspViaIso : Prop :=
  ∀ {l : ℕ} (D D' : SdDatum l), l.Prime → sdRes D → ∀ (al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D'),
    letI : DistribMulAction (DatumQuotientGroup D') (GradedPieceMod D'.de 0 l) := GradedPieceMod_act D'.de 0 l
    ∀ (L : FiniteModuleLimit (DatumQuotientGroup D') (GradedPieceMod D'.de 0 l)) (N : L.I → Subgroup (DatumQuotientGroup D')),
      IsGradedLevelSystem D' 0 (QuotientAddGroup.mk' (GradedPieceMultiples D'.de 0 l)) L N (fun _ => 1) →
      ParabolicCrossedHomValuesAugmentation (al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (sdJ D))) D.de D.c
          (GradedPieceMod D'.de 0 l) ∧
        CuspRestrictionH1Surjective (al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (sdJ D))) D.c (GradedPieceMod D'.de 0 l)

end G
end PadicSections
