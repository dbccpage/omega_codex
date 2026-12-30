import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
namespace ArtinAllFields.EF.Op.Th
open _root_.ArtinAllFields.Cx Sh Topology
variable {N : ℕ} {K : Type} [Field K] [NumberField K]

structure IwahoriDatum (T : Set (Pl K)) (Q I C : Subgroup (GA K N)) (L : Set (GA K N)) (τ : Q) : Prop where
  co : ∃ I₀, IsCompactOpenSubgroupAt T I₀ ∧ I = I₀.comap (part T)
  isOpen : IsOpen (C : Set (GA K N))
  le : C ≤ I
  off : ∀ g, part Tᶜ g ∈ C
  normal : ∀ i ∈ I, ∀ k ∈ C, i⁻¹ * k * i ∈ C
  sub : L ⊆ C
  dec : ∀ i ∈ I, ∃ q ∈ Q, ∃ l ∈ L, i = q * l
  up : ∀ q : Q, q.1 ∈ I → (τ * q * τ⁻¹).1 ∈ I
  down : ∀ l ∈ L, τ.1⁻¹ * l * τ.1 ∈ L
  small : ∀ V ∈ 𝓝 (1 : GA K N), ∃ n : ℕ, ∀ l ∈ L, ∀ i ∈ I, i⁻¹ * ((τ.1 ^ n)⁻¹ * l * τ.1 ^ n) * i ∈ V
  hts : ∃ (ι : Type) (_ : Finite ι) (h : ι → Q →* Multiplicative ℤ), (∀ x, ∀ q : Q, q.1 ∈ I → h x q = 1) ∧
    (∀ q, (∀ x, h x q = 1) → ∃ n : ℕ, (τ ^ n * q * (τ ^ n)⁻¹).1 ∈ I) ∧ (τ.1 ∈ I ∨ ∃ x, IsUnit (h x τ).toAdd)

end ArtinAllFields.EF.Op.Th
