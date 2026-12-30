import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.PrimeToEllPart

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def HasCrossedMaps (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ G : ℕ, 1 ≤ G ∧ ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧ ∃ b0 : ℕ,
  ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∃ η : HE.GK K → HE.Cl K,
    (∀ g, η g ^ (p ^ orderModPrimePow p l b - 1) = 1) ∧
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, η (g * h) = η g) ∧
    (∀ g h, η (g * h) = η g * g (η h)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ Si → ∀ g, HE.InertAt g w → η g = 1) ∧
    ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d → d ∣ orderModPrimePow p l b → ∀ g : HE.GK K,
      HE.Fr p g u (orderModPrimePow p l b) →
      η g = ((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^ (G * l ^ valPowOrderSubOne p l b)

def CrossedMapExists (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU → HasCrossedMaps p l S bU

def PrimeToEllPartOfCrossedMap : Prop :=
  NoE fun p l _ _ S _ bU _ => IsEquivariantPoints p S bU → HasCrossedMaps p l S bU → S2P p l S bU

theorem primeToPartHolds_of_crossedMapExists (RP : RepresentationClauseType) (hE : CrossedMapExists RP) (hG : PrimeToEllPartOfCrossedMap) : PrimeToEllPartStatement RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hR
  exact hG p l n hp hl hpl hn ka K hK hC S hS bU kl hB
    (hE p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hR)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
