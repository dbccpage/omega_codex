import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReducedTowerDefs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def ResidueAutomorphismLiftsToGalois : Prop :=
  ∀ (L N : Type) [Field L] [Field N] [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    (V : ValuationSubring N), (∀ ρ : N ≃ₐ[L] N, ∀ y, ρ y ∈ V ↔ y ∈ V) →
    ∀ φ : IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField V,
      (∀ (x : L) (h : algebraMap L N x ∈ V),
        φ (IsLocalRing.residue V ⟨_, h⟩) = IsLocalRing.residue V ⟨_, h⟩) →
      ∃ ρ : N ≃ₐ[L] N, ∀ (a : V) (h : ρ a ∈ V),
        IsLocalRing.residue V ⟨ρ a, h⟩ = φ (IsLocalRing.residue V a)

def LayerElementRootOfSplitProduct : Prop :=
  ∀ (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] (l n : ℕ)
    (S : Fin n → HPlace k₁ L) (W : ValuationSubring (twT k₁ L A l (Set.range S))), IsGaloisStableTowerValuation W →
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
    ∀ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N →
    ∃ (s : Multiset W) (P : Polynomial (towerRingComapBase W)), a ∈ s ∧
      (∀ b ∈ s, (b : twT k₁ L A l (Set.range S)) ∈ N) ∧
      P.map (grdOneLoc (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W (fun _ => Iff.rfl)) =
        (s.map fun b => Polynomial.X - Polynomial.C b).prod

end G
end PadicSections
