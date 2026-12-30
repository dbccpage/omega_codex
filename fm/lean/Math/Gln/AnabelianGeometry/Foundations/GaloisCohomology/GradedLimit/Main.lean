import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.KummerReduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.Isomorphism
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Main

namespace PadicSections
namespace G

theorem augmentationCuspViaIso_done : DatumInducedAugmentationValues ∧ DatumInducedCuspRealization ∧ AugmentationCuspViaIso :=
  ⟨datumInducedAugmentationValues_holds, datumInducedCuspRealization_holds, augmentationCuspViaIso_holds⟩

theorem augmentationCusp_done {l : ℕ} (D : SdDatum l) (hl : l.Prime) (hRes : sdRes D)
    (A : Type) [AddCommGroup A] [DistribMulAction (DatumQuotientGroup D) A] [TopologicalSpace A]
    (L : FiniteModuleLimit (DatumQuotientGroup D) A) (hL : L.Good) (Y : L.I → Type)
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction (DatumQuotientGroup D) (Y a)] (pt : ∀ a, Y a)
    (C : ∀ a, Y a → AddSubgroup (L.X a))
    (hint : ∀ a, DirectSum.IsInternal (C a)) (hpt : ∀ a, C a (pt a) = ⊥)
    (hC : ∀ a (g : DatumQuotientGroup D) (y : Y a) (m : L.X a), m ∈ C a y → g • m ∈ C a (g • y))
    (hfix : ∀ a (g : DatumQuotientGroup D), g • pt a = pt a)
    (hN : ∀ a, ∃ (N : Subgroup (DatumQuotientGroup D)), N.Normal ∧ IsOpen (N : Set (DatumQuotientGroup D)) ∧
      (∀ g ∈ N, ∀ x : L.X a, g • x = x))
    (hk : ∀ a, ∃ k : ℕ, ∀ x : L.X a, (l ^ k) • x = 0)
    (hst : ∀ a (N'' : Subgroup (DatumQuotientGroup D)), N''.Normal → IsOpen (N'' : Set (DatumQuotientGroup D)) →
      ∃ b, a ≤ b ∧ ∀ y : Y b, y ≠ pt b → MulAction.stabilizer (DatumQuotientGroup D) y ≤ N'') :
    ParabolicCrossedHomValuesAugmentation (QuotientGroup.mk' (sdJ D)) D.de D.c A ∧ CuspRestrictionH1Surjective (QuotientGroup.mk' (sdJ D)) D.c A :=
  augmentationCusp_graded datumInducedAugmentationValues_holds datumInducedCuspRealization_holds D hl hRes A L hL Y pt C hint hpt hC hfix hN hk hst

end G
end PadicSections
