import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.GaloisDefs02
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.FiniteLayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

def ResidueExtensionFiniteGalois : Prop :=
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
    ∀ hle : N ≤ (IntermediateField.fixedField U),
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    letI alg0 : Algebra (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
    letI : Module (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := alg0.toModule
    FiniteDimensional (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) ∧ IsGalois (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom))

def ResidueExtensionAbelianExponent : Prop :=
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
    ∀ hle : N ≤ (IntermediateField.fixedField U),
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    letI alg0 : Algebra (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
    letI : Module (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := alg0.toModule
    (∀ σ τ : IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom), σ * τ = τ * σ) ∧ ∀ σ : IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom), σ ^ l = 1

def LayerResidueExtensionUnramified : Prop :=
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
    ∀ hle : N ≤ (IntermediateField.fixedField U),
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    letI alg0 : Algebra (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
    letI : Module (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := alg0.toModule
    ∀ hov : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))),
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) := (grdOneResHom (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) hov).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
      ((grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).comp (grdOneResHom (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) hov)).toAlgebra
    ∀ (V : HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom))) (σ : IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)), (∀ a, σ a ∈ V.1 ↔ a ∈ V.1) → σ = 1

end G
end PadicSections
