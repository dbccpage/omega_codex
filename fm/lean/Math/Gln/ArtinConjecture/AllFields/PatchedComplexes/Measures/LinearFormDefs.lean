import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open ArtinSoluble Iwasawa IsLocalRing
variable {Λ G : Type} [CommRing Λ] [IsLocalRing Λ] [CommGroup G] [TopologicalSpace G]

def IsLetter (l : G → Λ) : Prop := ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ g, ∀ h ∈ U, l (g * h) - l g ∈ maximalIdeal Λ ^ n

def integ (μ : Iwasawa Λ G) (l : G → Λ) : Λ :=
  Classical.epsilon fun r => ∀ (n : ℕ) (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup → Λ),
    (∀ g : G, l g - c g ∈ maximalIdeal Λ ^ n) → r - (proj U μ).coeff.sum (fun g a => a * c g) ∈ maximalIdeal Λ ^ n

def conv (μ : Iwasawa Λ G) (l : G → Λ) (g : G) : Λ := integ μ fun h => l (g * h)

end ArtinAllFields.CyclicPatchedModules
