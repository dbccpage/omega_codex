import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.GradedPieceLift
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.ModuleStatements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.InvariantsVanishStatement

namespace PadicSections
namespace G

def QuotientInfiniteTorsionFree (l : ℕ) : Prop :=
  l.Prime → ∀ D : SdDatum l, LfSdAx D →
    Infinite (DatumQuotientGroup D) ∧ (∀ (g : DatumQuotientGroup D) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
      ∀ i, (QuotientGroup.mk' (sdJ D) (D.c i)) ≠ 1

def KummerFactsForLift (l : ℕ) : Prop := GradedPieceLevelSystemExists l → AbelianModPrimeLevelSystemExists l → AllLiftingCohomologyFacts l

def KummerFactsOfLevelSystem (l : ℕ) : Prop := GradedPieceLevelSystemExists l → GradedModuleCuspInvariantsVanish l → QuotientInfiniteTorsionFree l → AllGradedPieceFacts l

end G
end PadicSections
