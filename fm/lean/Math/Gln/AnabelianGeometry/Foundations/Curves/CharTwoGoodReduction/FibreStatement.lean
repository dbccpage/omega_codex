import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def IsKloostermanGeometricFibre {F : Type} [Field F] [Fintype F] (a₀ : AlgebraicClosure F)
    {Y : Type} [Field Y] [Algebra (AlgebraicClosure F) Y] (z y : Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[AlgebraicClosure F] Y)) : Prop :=
  IsFunField (AlgebraicClosure F) Y ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) Y g) ∧ z ≠ 0 ∧
  y ^ 2 + y = z ^ 21 + (algebraMap (AlgebraicClosure F) Y a₀ / z) ^ 21 ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y)) ∧
  ∀ h : ShiftScaleGroup 2 F,
    κ h z = algebraMap (AlgebraicClosure F) Y (algebraMap F _ ((h.2 : F) ^ 3)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

theorem isKloostermanFibre_of_geometricFibre {F : Type} [Field F] [Fintype F] {a₀ : F} {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] {z y : Y} {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[AlgebraicClosure F] Y)}
    (h : IsKloostermanGeometricFibre (algebraMap F (AlgebraicClosure F) a₀) z y κ) :
    IsKloostermanFibre a₀ z y κ := h

def KloostermanFibreExists : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ a₀ : AlgebraicClosure F, a₀ ≠ 0 →
  ∃ (Y₀ : Type) (_ : Field Y₀) (_ : Algebra (AlgebraicClosure F) Y₀) (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup 2 F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsKloostermanGeometricFibre a₀ z₀ y₀ κ₀ ∧
    ∀ a₁ : F, algebraMap F (AlgebraicClosure F) a₁ = a₀ →
      ∃ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s

def KloostermanGoodModel : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)) (io : Y ≃ₐ[RatFuncClosure F] Y), IsKloostermanGenericCurve c d z y σ κ io →
  ∀ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
  ∀ (e : IsLocalRing.ResidueField w ≃+* AlgebraicClosure F),
    (∀ (c' : F) (hc : algebraMap F (RatFuncClosure F) c' ∈ w),
      e (IsLocalRing.residue w ⟨_, hc⟩) = algebraMap F (AlgebraicClosure F) c') →
  ∀ t₀ : AlgebraicClosure F,
    (∀ ht : HE.ratFuncVariableInClosure (F := F) ∈ w, e (IsLocalRing.residue w ⟨_, ht⟩) = t₀) →
    algebraMap F _ c + algebraMap F _ d * t₀ ≠ 0 →
  ∀ (Y₀ : Type) [Field Y₀] [Algebra (AlgebraicClosure F) Y₀] (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup 2 F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)),
    IsKloostermanGeometricFibre (algebraMap F _ c + algebraMap F _ d * t₀) z₀ y₀ κ₀ →
  letI : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  ∃ G : GoodRed (RatFuncClosure F) w Y Y₀, G.NoDefect ∧ z ∈ G.A ∧ y ∈ G.A ∧ G.red z = z₀ ∧ G.red y = y₀ ∧
    (∀ (h : ShiftScaleGroup 2 F) (a : Y), a ∈ G.A → κ h a ∈ G.A ∧ G.red (κ h a) = κ₀ h (G.red a)) ∧
    ∀ g : HE.GK (RatFunc F), (∀ a, g a ∈ w ↔ a ∈ w) → ∀ s : Y₀ ≃+* Y₀, s z₀ = z₀ → s y₀ = y₀ →
      (∀ (c' : RatFuncClosure F) (hc : c' ∈ w) (hgc : g c' ∈ w),
        s (algebraMap (AlgebraicClosure F) Y₀ (e (IsLocalRing.residue w ⟨c', hc⟩))) =
          algebraMap (AlgebraicClosure F) Y₀ (e (IsLocalRing.residue w ⟨g c', hgc⟩))) →
      ∀ a : Y, a ∈ G.A → σ g a ∈ G.A ∧ G.red (σ g a) = s (G.red a)

end G
end PadicSections
