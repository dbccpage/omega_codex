import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Classical in
def inducedCharacterFromCyclic {Ga : Type} [Group Ga] (x : Ga) (ψ : Subgroup.zpowers x →* ℂˣ) (z : Ga) : ℂ :=
  ∑ᶠ g : Ga, if h : g * z * g⁻¹ ∈ Subgroup.zpowers x then ((ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0

def ZpowersConjugateOfMarks : Prop :=
  ∀ (Ga : Type) [Group Ga] [Finite Ga] (x y : Ga),
    (∀ H : Subgroup Ga, Nat.card (MulAction.fixedBy (Ga ⧸ H) x) =
      Nat.card (MulAction.fixedBy (Ga ⧸ H) y)) →
    ∃ g : Ga, Subgroup.zpowers (g * x * g⁻¹) = Subgroup.zpowers y

def FourierConjugateOfInducedCharacters : Prop :=
  ∀ (Ga : Type) [Group Ga] [Finite Ga] (x y : Ga),
    (∀ ψ : Subgroup.zpowers x →* ℂˣ, inducedCharacterFromCyclic x ψ x = inducedCharacterFromCyclic x ψ y) → IsConj x y

def ConjugateOfFiniteQuotients : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (x y : P),
    (∀ (N : Subgroup P) [N.Normal], IsOpen (N : Set P) →
      IsConj (QuotientGroup.mk x : P ⧸ N) (QuotientGroup.mk y)) → IsConj x y


end G
end PadicSections

end
