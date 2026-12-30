import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.CrossedMap

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

abbrev cyclotomicFixingSubgroup (l b : ℕ) : Subgroup (HE.GK K) := (HE.adjRoots (K := K) l b).fixingSubgroup

def CyclotomicLayerGaloisCharacters (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ G : ℕ, 1 ≤ G ∧ ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧ ∃ b0 : ℕ,
  ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∃ et : HE.GK K → HE.Cl K,
    (∀ h ∈ cyclotomicFixingSubgroup (K := K) l b, et h ^ (p ^ orderModPrimePow p l b - 1) = 1) ∧
    (∀ h ∈ cyclotomicFixingSubgroup (K := K) l b, ∀ h' ∈ cyclotomicFixingSubgroup (K := K) l b, et (h * h') = et h * et h') ∧
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ N ≤ cyclotomicFixingSubgroup (K := K) l b ∧
      ∀ h ∈ N, et h = 1) ∧
    (∀ g : HE.GK K, ∀ h ∈ cyclotomicFixingSubgroup (K := K) l b, et (g * h * g⁻¹) = g (et h)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ Si →
      ∀ h ∈ cyclotomicFixingSubgroup (K := K) l b, HE.InertAt h w → et h = 1) ∧
    ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d → ∀ D : ℕ, 0 < D → d ∣ D → orderModPrimePow p l b ∣ D →
      ∀ g ∈ cyclotomicFixingSubgroup (K := K) l b, HE.Fr p g u D →
      et g = ((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^
        (G * l ^ valPowOrderSubOne p l b * ((p ^ D - 1) / (p ^ orderModPrimePow p l b - 1)))

def CyclotomicLayerGaloisCharactersExist (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU → CyclotomicLayerGaloisCharacters p l S bU

def CrossedMapOfGaloisCharacters : Prop :=
  NoE fun p l _ _ S _ bU _ => IsEquivariantPoints p S bU → CyclotomicLayerGaloisCharacters p l S bU → HasCrossedMaps p l S bU

theorem crossedMapExists_of_galoisCharacters (RP : RepresentationClauseType) (hE : CyclotomicLayerGaloisCharactersExist RP) (hX : CrossedMapOfGaloisCharacters) : CrossedMapExists RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hR
  exact hX p l n hp hl hpl hn ka K hK hC S hS bU kl hB
    (hE p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hR)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
