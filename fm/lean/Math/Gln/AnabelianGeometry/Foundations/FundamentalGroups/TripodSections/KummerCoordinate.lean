import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.ActionOnKernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange

namespace PadicSections
namespace G

def SectionHasStep : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K),
    GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ s : W →* Fin0.TripodPairGroup K l, Continuous s → (∀ g, Fin0.Tpi K l (s g) = g) →
    ∃ (k : ℕ) (z la : Fin0.TM K l), Fin0St.IsTripodCoordinateStep l k z la ∧ Fin0.ActsAsCuspGenerators ze s la

end G
end PadicSections
