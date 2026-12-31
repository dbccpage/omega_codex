import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.PlaceCorrespondence

noncomputable section

namespace PadicSections
namespace G

open B

section Br

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}
  {W : ValuationSubring (twT k₁ L A l (Set.range S))}
  [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]
  (N : IntermediateField L (twT k₁ L A l (Set.range S)))
  [Algebra (IsLocalRing.ResidueField O) (layerResidueField W N)]

theorem placeCorrespondence_finite (hW : TowerValuationLiesOver O W) (hSt : IsGaloisStableTowerValuation W)
    (hA : ∀ z, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) z
      = algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W z))
    (hK : ∀ c, ((algebraMap (IsLocalRing.ResidueField O) (layerResidueField W N) c : layerResidueField W N) :
      AlgebraicClosure (IsLocalRing.ResidueField W)) =
        algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W (constantResidueToBaseResidue hW c)))
    (Z : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    (γ : layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)
    (σ₀ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hσ₀ : σ₀ ∈ Z)
    (hact : ∀ a : W, ∀ haN : (a : twT k₁ L A l (Set.range S)) ∈ N,
      ((γ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
        AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ₀ a, (hSt σ₀ a).2 a.2⟩)
    (hF : (galoisFixedPlaces (K := IsLocalRing.ResidueField O) γ).Finite) :
    (layerResidueStablePlaces hW hSt Z N).Finite := by
  refine Set.Finite.subset (Set.Finite.image (layerResidueElementsUnderPlace N) hF) ?_
  intro P hP
  obtain ⟨Q, hQ, e⟩ := placeCorrespondence_onto N hW hSt hA hK Z γ σ₀ hσ₀ hact P hP
  exact ⟨Q, hQ, e⟩

end Br

end G
end PadicSections
