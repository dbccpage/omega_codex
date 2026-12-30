import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.Statements

noncomputable section

namespace PadicSections
namespace G

open B

def DecompositionImageBoundData (p l n g : ℕ) (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L]
    [Algebra k₁ L] [Field A] [Algebra L A] (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (U : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) : Prop :=
  UltralimitFunctionField.PicAll ∧ p.Prime ∧ l.Prime ∧ p ≠ l ∧
    (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) ∧
    HR.IsHyperbolicCurveData k₁ L A g S ∧ HasCurveCyclicQuotientCounts k₁ L A l g S ∧ GrdRankOne O ∧ HR.InO k₁ L A l S O ∧
    FiniteDimensional L N ∧ IsOpen (U : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) ∧ U ≤ grdOneH N ∧
    (∀ h ∈ grdOneH N, ∀ u ∈ U, h * u * h⁻¹ ∈ U)

def InertiaConditionPassesToLayer : Prop :=
  ∀ (p l n g : ℕ) (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L]
    [Algebra k₁ L] [Field A] [Algebra L A] (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (U : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))),
    DecompositionImageBoundData p l n g k₁ L A S O N U → grdOneH0 (l := l) N ≤ U →
    ∀ V : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O V →
    ∀ σ ∈ grdOneH N,
      (∀ y ∈ IntermediateField.fixedField U, σ y ∈ V ↔ y ∈ V) →
      (∀ y ∈ IntermediateField.fixedField U, y ∈ V → V.valuation (σ y - y) < 1) → σ ∈ U

def DecompositionImageBoundAbelianLayer : Prop :=
  ∀ (p l n g : ℕ) (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L]
    [Algebra k₁ L] [Field A] [Algebra L A] (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (U : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))),
    DecompositionImageBoundData p l n g k₁ L A S O N U →
    (∀ a ∈ grdOneH N, a ^ l ∈ U) → (∀ a ∈ grdOneH N, ∀ b ∈ grdOneH N, a * b * a⁻¹ * b⁻¹ ∈ U) →
    (∀ V : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O V →
      ∀ σ ∈ grdOneH N,
        (∀ y ∈ IntermediateField.fixedField U, σ y ∈ V ↔ y ∈ V) →
        (∀ y ∈ IntermediateField.fixedField U, y ∈ V → V.valuation (σ y - y) < 1) → σ ∈ U) →
    ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → ∀ gW : ℤ,
      grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW →
      U.relIndex ((grdOneD W ⊓ grdOneH N) ⊔ U) ≤ l ^ (2 * gW.toNat)

def UnramifiedExponentExtensionDegreeBound : Prop :=
  ∀ (κ₀ κ κ₁ : Type) [Field κ₀] [IsAlgClosed κ₀] [Field κ] [Field κ₁] [Algebra κ₀ κ]
    [Algebra κ κ₁] [Algebra κ₀ κ₁] [IsScalarTower κ₀ κ κ₁] (p l : ℕ) (g : ℤ), p.Prime →
    CharP κ₀ p → l.Prime → l ≠ p → IsFunField κ₀ κ → IsGenus κ₀ κ g → FiniteDimensional κ κ₁ →
    IsGalois κ κ₁ → (∀ σ τ : κ₁ ≃ₐ[κ] κ₁, σ * τ = τ * σ) → (∀ σ : κ₁ ≃ₐ[κ] κ₁, σ ^ l = 1) →
    (∀ (V : HPlace κ₀ κ₁) (σ : κ₁ ≃ₐ[κ] κ₁), (∀ a, σ a ∈ V.1 ↔ a ∈ V.1) → σ = 1) →
    Module.finrank κ κ₁ ≤ l ^ (2 * g.toNat)

end G
end PadicSections
