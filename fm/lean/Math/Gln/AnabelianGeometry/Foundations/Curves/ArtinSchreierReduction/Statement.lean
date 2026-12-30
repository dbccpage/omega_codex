import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def IsArtinSchreierFibre (p : ℕ) {F : Type} [Field F] [Fintype F] (t₀ : AlgebraicClosure F)
    {Y : Type} [Field Y] [Algebra (AlgebraicClosure F) Y] (z y : Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[AlgebraicClosure F] Y)) : Prop :=
  IsFunField (AlgebraicClosure F) Y ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) Y g) ∧
  y ^ p - y = z ^ (2 * (Fintype.card F - 1)) +
    algebraMap (AlgebraicClosure F) Y t₀ * z ^ (Fintype.card F - 1) ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y)) ∧
  ∀ h : ShiftScaleGroup p F,
    κ h z = algebraMap (AlgebraicClosure F) Y (algebraMap F _ (h.2 : F)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

def ArtinSchreierFibresExist : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ t₀ : AlgebraicClosure F,
  ∃ (Y₀ : Type) (_ : Field Y₀) (_ : Algebra (AlgebraicClosure F) Y₀) (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup p F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsArtinSchreierFibre p t₀ z₀ y₀ κ₀ ∧
    ∀ t₁ : F, algebraMap F (AlgebraicClosure F) t₁ = t₀ →
      ∃ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s

def ArtinSchreierGoodReduction : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)), IsGenericArtinSchreierCurve p z y σ κ →
  ∀ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
  ∀ (e : IsLocalRing.ResidueField w ≃+* AlgebraicClosure F),
    (∀ (c : F) (hc : algebraMap F (RatFuncClosure F) c ∈ w),
      e (IsLocalRing.residue w ⟨_, hc⟩) = algebraMap F (AlgebraicClosure F) c) →
  ∀ t₀ : AlgebraicClosure F,
    (∀ ht : HE.ratFuncVariableInClosure (F := F) ∈ w, e (IsLocalRing.residue w ⟨_, ht⟩) = t₀) →
  ∀ (Y₀ : Type) [Field Y₀] [Algebra (AlgebraicClosure F) Y₀] (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup p F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsArtinSchreierFibre p t₀ z₀ y₀ κ₀ →
  letI : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  ∃ G : GoodRed (RatFuncClosure F) w Y Y₀, G.NoDefect ∧ z ∈ G.A ∧ y ∈ G.A ∧ G.red z = z₀ ∧ G.red y = y₀ ∧
    (∀ (h : ShiftScaleGroup p F) (a : Y), a ∈ G.A → κ h a ∈ G.A ∧ G.red (κ h a) = κ₀ h (G.red a)) ∧
    ∀ g : HE.GK (RatFunc F), (∀ a, g a ∈ w ↔ a ∈ w) → ∀ s : Y₀ ≃+* Y₀, s z₀ = z₀ → s y₀ = y₀ →
      (∀ (c : RatFuncClosure F) (hc : c ∈ w) (hgc : g c ∈ w),
        s (algebraMap (AlgebraicClosure F) Y₀ (e (IsLocalRing.residue w ⟨c, hc⟩))) =
          algebraMap (AlgebraicClosure F) Y₀ (e (IsLocalRing.residue w ⟨g c, hgc⟩))) →
      ∀ a : Y, a ∈ G.A → σ g a ∈ G.A ∧ G.red (σ g a) = s (G.red a)

end G
end PadicSections
