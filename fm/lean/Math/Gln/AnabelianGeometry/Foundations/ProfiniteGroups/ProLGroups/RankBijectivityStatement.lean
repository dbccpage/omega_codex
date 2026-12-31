import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections.G

def GenModLHom (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) : Type :=
  {φ : U →* Multiplicative (ZMod l) // IsOpen (φ.ker : Set U)}

def ProEllSurjectionBijectiveOfRanks : Prop :=
  ∀ (l : ℕ) (G F : Type) [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F],
    l.Prime → PadicSections.IsProP l G → PadicSections.IsProP l F →
    ∀ π : G →* F, Continuous π → Function.Surjective π →
    (∀ H : Subgroup F, IsOpen (H : Set F) →
      Finite (GenModLHom l H) ∧ Nat.card (GenModLHom l (H.comap π)) = Nat.card (GenModLHom l H)) →
    Function.Bijective π

end PadicSections.G
