import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.LevelRelations
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def GradedModuleCuspInvariantsVanish (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → ∀ k : ℕ,
    letI : DistribMulAction (DatumQuotientGroup D) (LfM D.de k) := quotientDistribMulAction D.de k
    ∀ [TopologicalSpace (LfM D.de k)] (L : FiniteModuleLimit (DatumQuotientGroup D) (LfM D.de k))
      (N : L.I → Subgroup (DatumQuotientGroup D)) (c : L.I → ℕ),
      IsGradedLevelSystem D k (AddMonoidHom.id _) L N c →
      Infinite (DatumQuotientGroup D) →
      (∀ (g : DatumQuotientGroup D) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) →
      (∀ i, (QuotientGroup.mk' (sdJ D) (D.c i)) ≠ 1) →
      CuspGeneratorsFixOnlyZero (fun i => QuotientGroup.mk' (sdJ D) (D.c i)) (LfM D.de k) ∧
        HasTrivialInvariants (DatumQuotientGroup D) (LfM D.de k)

end G
end PadicSections

end
