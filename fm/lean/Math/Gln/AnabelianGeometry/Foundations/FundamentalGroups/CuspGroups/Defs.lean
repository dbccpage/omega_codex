import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.CuspRelabelling
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ConjugatePlaceStabilizer

noncomputable section

namespace PadicSections
namespace G

open B

def CuspGroupsReductionLabelling : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) g Sb →
      ∀ hin : (∀ a : W, grdOneRed W a ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)),
    ∀ ρ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) →* towerGaloisGroup₂ k₁ L A l (Set.range S), Continuous ρ → Function.Surjective ρ →
      (∀ (τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) (a : W) (h : ρ τ a ∈ W),
        ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨ρ τ a, h⟩) →
        ∀ i : Fin n, ∃ j : Fin n, ∀ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 →
          ∃ Wq : towerPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
            twOverSet (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) {Sb j} _ Wq.1 ∧
            (twStab Wq).map ρ = twStab Wp

def TowerPlacesConjugate : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (W₁ W₂ : towerPlace k L A l S),
    W₁.1.comap (algebraMap L (twT k L A l S)) = W₂.1.comap (algebraMap L (twT k L A l S)) →
    ∃ σ : towerGaloisGroup₂ k L A l S, W₂ = ConjugatePlaceStabilizer.placeComap σ W₁

def TowerPlaceOverExists : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (V : HPlace k L),
    ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L (twT k L A l S)) = V.1

theorem mem_twStab_placeComap_iff {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (σ x : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    x ∈ twStab (ConjugatePlaceStabilizer.placeComap σ W) ↔ σ * x * σ⁻¹ ∈ twStab W := by
  constructor
  · intro h b
    have := h (σ⁻¹ b)
    rw [ConjugatePlaceStabilizer.placeComap_mem, ConjugatePlaceStabilizer.placeComap_mem] at this
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using this
  · intro h a
    rw [ConjugatePlaceStabilizer.placeComap_mem, ConjugatePlaceStabilizer.placeComap_mem]
    have := h (σ a)
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using this

end G
end PadicSections
