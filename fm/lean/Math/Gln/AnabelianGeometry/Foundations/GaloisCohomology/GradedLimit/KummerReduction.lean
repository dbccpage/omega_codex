import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.GradedReduction

namespace PadicSections
namespace G

theorem augmentationCusp_graded (hAx2 : DatumInducedAugmentationValues) (hAx3 : DatumInducedCuspRealization)
    {l : ℕ} (D : SdDatum l) (hl : l.Prime) (hRes : sdRes D)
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
    ParabolicCrossedHomValuesAugmentation (QuotientGroup.mk' (sdJ D)) D.de D.c A ∧ CuspRestrictionH1Surjective (QuotientGroup.mk' (sdJ D)) D.c A := by
  have h0 : FactorsThroughPrimaryInduced l L := inducedFactoringOfGrading_holds l (DatumQuotientGroup D) A L Y pt C hint hpt hC hfix hN hk hst
  have hπ : Continuous (QuotientGroup.mk' (sdJ D)) := continuous_quot_mk
  have hfg := isTopologicallyFG₂_of_datum D
  obtain ⟨h2f, h2b⟩ := primaryLevelAugmentation_holds l (Fin D.r) (DatumQuotientGroup D) D.E A _ D.de D.c L hπ h0 (hAx2 l D hl hRes)
  exact ⟨inverseLimitAugmentationValues_holds (Fin D.r) (DatumQuotientGroup D) D.E A _ D.de D.c L hL hπ hfg h2f h2b,
    inverseLimitCuspRealization_holds (Fin D.r) (DatumQuotientGroup D) D.E A _ D.c L hL hπ hfg
      (primaryLevelCuspRealization_holds l (Fin D.r) (DatumQuotientGroup D) D.E A _ D.c L hπ h0 (hAx3 l D hl hRes))⟩

def AugmentationCuspViaIso : Prop :=
  DatumInducedAugmentationValues → DatumInducedCuspRealization → ∀ {l : ℕ} (D : SdDatum l), l.Prime → sdRes D →
    ∀ (D' : Type) [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] (al : DatumQuotientGroup D ≃ₜ* D')
    (A : Type) [AddCommGroup A] [DistribMulAction D' A] [TopologicalSpace A]
    (L : FiniteModuleLimit D' A), L.Good → ∀ (Y : L.I → Type)
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction D' (Y a)] (pt : ∀ a, Y a)
    (C : ∀ a, Y a → AddSubgroup (L.X a)),
    (∀ a, DirectSum.IsInternal (C a)) → (∀ a, C a (pt a) = ⊥) →
    (∀ a (g : D') (y : Y a) (m : L.X a), m ∈ C a y → g • m ∈ C a (g • y)) →
    (∀ a (g : D'), g • pt a = pt a) →
    (∀ a, ∃ (N : Subgroup D'), N.Normal ∧ IsOpen (N : Set D') ∧
      (∀ g ∈ N, ∀ x : L.X a, g • x = x)) →
    (∀ a, ∃ k : ℕ, ∀ x : L.X a, (l ^ k) • x = 0) →
    (∀ a (N'' : Subgroup D'), N''.Normal → IsOpen (N'' : Set D') →
      ∃ b, a ≤ b ∧ ∀ y : Y b, y ≠ pt b → MulAction.stabilizer D' y ≤ N'') →
    ParabolicCrossedHomValuesAugmentation (al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (sdJ D))) D.de D.c A ∧
      CuspRestrictionH1Surjective (al.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (sdJ D))) D.c A

end G
end PadicSections
