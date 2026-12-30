import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Kummer
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Statement

namespace PadicSections
namespace G

theorem isTopologicallyFG₂_of_datum {l : ℕ} (D : SdDatum l) : IsTopologicallyFG₂ D.E := by
  obtain ⟨s, hs⟩ := D.fg
  refine ⟨(s : Set D.E), s.finite_toSet, ?_⟩
  have h := congrArg (fun H : Subgroup D.E => (H : Set D.E)) hs
  simpa [Subgroup.topologicalClosure_coe] using h

theorem kummerCrossedHomFacts_datum (hLim1 : InverseLimitCuspPrincipal) (hRefinedLimitTwoBlocks : InverseLimitAugmentationValues) (hLim3 : InverseLimitCuspRealization)
    (hLev1 : PrimaryLevelCuspPrincipal) (hIsRightInvariantTwoCochainOn : PrimaryLevelAugmentation) (hSystemLevelInductionGL3 : PrimaryLevelCuspRealization)
    (hAx1 : DatumInducedCuspPrincipal) (hAx2 : DatumInducedAugmentationValues) (hAx3 : DatumInducedCuspRealization)
    {l : ℕ} (D : SdDatum l) (hl : l.Prime) (hRes : sdRes D) (hNm : sdNm D)
    (A : Type) [AddCommGroup A] [DistribMulAction (DatumQuotientGroup D) A] [TopologicalSpace A]
    (L : FiniteModuleLimit (DatumQuotientGroup D) A) (hL : L.Good) (h0 : FactorsThroughPrimaryInduced l L)
    (h1a : CuspGeneratorsFixOnlyZero (fun i => QuotientGroup.mk' (sdJ D) (D.c i)) A) (h1b : HasTrivialInvariants (DatumQuotientGroup D) A) :
    KummerCrossedHomFacts (QuotientGroup.mk' (sdJ D)) D.de D.c A := by
  have hπ : Continuous (QuotientGroup.mk' (sdJ D)) := continuous_quot_mk
  have hfg := isTopologicallyFG₂_of_datum D
  obtain ⟨h2f, h2b⟩ := hIsRightInvariantTwoCochainOn l (Fin D.r) (DatumQuotientGroup D) D.E A _ D.de D.c L hπ h0 (hAx2 l D hl hRes)
  exact kummerCrossedHomFacts_of _ D.de D.c A h1a h1b
    (hLim1 (Fin D.r) (DatumQuotientGroup D) A _ L hL (hLev1 l (Fin D.r) (DatumQuotientGroup D) A _ L h0 (hAx1 l D hl hRes hNm)))
    (hRefinedLimitTwoBlocks (Fin D.r) (DatumQuotientGroup D) D.E A _ D.de D.c L hL hπ hfg h2f h2b)
    (hLim3 (Fin D.r) (DatumQuotientGroup D) D.E A _ D.c L hL hπ hfg
      (hSystemLevelInductionGL3 l (Fin D.r) (DatumQuotientGroup D) D.E A _ D.c L hπ h0 (hAx3 l D hl hRes)))

end G
end PadicSections
