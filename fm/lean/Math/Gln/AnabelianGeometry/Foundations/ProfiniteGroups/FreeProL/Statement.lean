import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

namespace PadicSections
namespace G

def DenseOfSeparatingCharacters : Prop :=
  ∀ (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G →
    ∀ x : Fin d → G, (∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup G),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂) →
    Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)

def KernelDescentThroughCharacters : Prop :=
  ∀ (l : ℕ) (F P : Type) [Group F] [Group P] [Finite P], l.Prime → IsPGroup l P →
    ∀ (ψ : F →* P) (Q : Subgroup F → Prop), Q ⊤ →
    (∀ K : Subgroup F, Q K → ∀ χ : K →* Multiplicative (ZMod l), χ ≠ 1 →
      Q ((χ.ker).map K.subtype)) → Q ψ.ker

def SchreierGeneratorsCharacterKer : Prop :=
  ∀ (l : ℕ) (F : Type) [Group F], l.Prime → ∀ (K : Subgroup F) (S : Finset F),
    Subgroup.closure (S : Set F) = K → ∀ χ : K →* Multiplicative (ZMod l), χ ≠ 1 →
    ∃ T : Finset F, T.card ≤ l * (S.card - 1) + 1 ∧
      Subgroup.closure (T : Set F) = (χ.ker).map K.subtype

def CharacterKerIndexPrime : Prop :=
  ∀ (l : ℕ) (F : Type) [Group F], l.Prime → ∀ (K : Subgroup F)
    (χ : K →* Multiplicative (ZMod l)), χ ≠ 1 → ((χ.ker).map K.subtype).index = l * K.index

def CharacterCardLePowGenerators : Prop :=
  ∀ (l : ℕ) (F : Type) [Group F], l.Prime → ∀ (K : Subgroup F) (S : Finset F),
    Subgroup.closure (S : Set F) = K →
    Finite (K →* Multiplicative (ZMod l)) ∧ Nat.card (K →* Multiplicative (ZMod l)) ≤ l ^ S.card

def DenseHomPreservesIndex : Prop :=
  ∀ (G F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group F] (π : F →* G),
    Dense (Set.range π) → ∀ H : Subgroup G, IsOpen (H : Set G) → (H.comap π).index = H.index

def ComapCharacterKerFromOpen : Prop :=
  ∀ (l : ℕ) (G F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group F]
    (π : F →* G), Dense (Set.range π) → ∀ H : Subgroup G, IsOpen (H : Set G) →
    Finite (H.comap π →* Multiplicative (ZMod l)) →
    Nat.card (H.comap π →* Multiplicative (ZMod l)) ≤ Nat.card (CgChar l H) →
    ∀ χ : H.comap π →* Multiplicative (ZMod l), ∃ H' : Subgroup G, IsOpen (H' : Set G) ∧
      H'.comap π = (χ.ker).map (H.comap π).subtype

def OpenSubgroupKerOfFactorization : Prop :=
  ∀ (G F P : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group F] [Group P]
    (π : F →* G), Dense (Set.range π) → ∀ (ψ : F →* P) (H : Subgroup G), IsOpen (H : Set G) →
    H.comap π = ψ.ker → ∃ φ : G →* P, φ.ker = H ∧ ∀ w, φ (π w) = ψ w

end G
end PadicSections
