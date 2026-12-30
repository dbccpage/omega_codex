import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part03
import Gln.AnabelianGeometry.Foundations.Statements.PRank.TorsionClassNumbers

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

def OpenLevelAbstractSetting : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ r : M ka₂ K₂ l,
    ∃ (X X' : Type) (τ : Equiv.Perm X) (τ' : Equiv.Perm X') (P0 : X) (P0' : X')
      (Pr : AddSubgroup (X →₀ ℤ)) (Pr' : AddSubgroup (X' →₀ ℤ)) (Q g : ℕ),
      AbstractFrobeniusSetting X τ P0 Pr Q g ∧ AbstractFrobeniusSetting X' τ' P0' Pr' Q g ∧
      (∃ e : X ≃ X', ∀ x, e (τ x) = τ' (e x)) ∧
      {x : AbstractPicZero X Pr | 2 • x = 0}.Finite ∧ {x : AbstractPicZero X Pr | (2 ^ 2) • x = 0}.Finite ∧
      {x : AbstractPicZero X' Pr' | 2 • x = 0}.Finite ∧ {x : AbstractPicZero X' Pr' | (2 ^ 2) • x = 0}.Finite ∧
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) 2 = Nat.card {x : AbstractPicZero X Pr | 2 • x = 0} ∧
      valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) 2 = Nat.card {x : AbstractPicZero X' Pr' | 2 • x = 0}

def ExistsLthRootInTower : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ f : FixedFieldInfDelta H, f ≠ 0 → ∃ r : M ka₂ K₂ l, r ^ l = (f : M ka₂ K₂ l)

def StabilizerOpen : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    (∀ r : M ka₂ K₂ l, IsOpenSub (stabIn H r)) ∧ stabIn H 1 = H

def PicTorsionComparisonTransfer : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 f f' →
      (¬ ∃ c : FixedFieldInfDelta H, c ^ l = f) → ∀ r : M ka₂ K₂ l, r ^ l = (f : M ka₂ K₂ l) →
      valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) l →
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) l →
      valuationPicZeroTorsionCard (FixedFieldInfDelta H) 2 = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) 2 →
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) 2 = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) 2 →
      ∀ (t : FixedFieldInfDelta H) (BB Df : ValuationDivisor₂ (FixedFieldInfDelta H)) (t' : FixedFieldInfDelta (partner al H))
        (BB' Df' : ValuationDivisor₂ (FixedFieldInfDelta (partner al H))),
        IsDivisorOfForm (KaehlerDifferential.D ℤ _ t) (2 • BB) → IsDivisorOf f Df →
        IsDivisorOfForm (KaehlerDifferential.D ℤ _ t') (2 • BB') → IsDivisorOf f' Df' →
        (IsOrdinaryKummerCover l BB Df ↔ IsOrdinaryKummerCover l BB' Df')

end G
end PadicSections
