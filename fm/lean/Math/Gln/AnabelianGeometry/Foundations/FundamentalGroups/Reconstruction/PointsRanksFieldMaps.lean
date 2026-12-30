import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation

noncomputable section

namespace PadicSections
namespace G

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def PlaceMatchingProps (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l)) : Prop :=
  be ⊤ = ⊤ ∧
  (∀ (g : Gal ka₂ K₂ l) V, be (galoisImageValuationSubring g V) = galoisImageValuationSubring (al g) (be V)) ∧
  (∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ V W,
    restrictValuationSubring (FixedFieldInfDelta H) V = restrictValuationSubring (FixedFieldInfDelta H) W ↔
      restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V) = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be W)) ∧
  (∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) l) ∧
  ∃ u : (ZMod l)ˣ, ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 f f' →
      ∀ V, V ≠ ⊤ → ∀ m m' : ℤ, HasOrderAtValuationSubring (restrictValuationSubring (FixedFieldInfDelta H) V) f m →
        HasOrderAtValuationSubring (restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) f' m' → (m' : ZMod l) = (u : ZMod l) * m

def KummerCoverTwoRankEq (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) : Prop :=
  ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ r : M ka₂ K₂ l, r ^ l ∈ FixedFieldInfDelta H →
    valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) 2 = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) 2

def KeepsPrincipalDivisors (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l)) : Prop :=
  ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (D : ValuationDivisor₂ (FixedFieldInfDelta H)) (D' : ValuationDivisor₂ (FixedFieldInfDelta (partner al H))),
      (∀ V, D (restrictValuationSubring (FixedFieldInfDelta H) V) = D' (restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V))) →
        (IsPrincipalValuationDivisor₂ D ↔ IsPrincipalValuationDivisor₂ D')

def IsConstM {ka K : Type} [Finite ka] [Field K] {l : ℕ} (c : M ka K l) : Prop :=
  (c : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K)

def LevelFieldMaps (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l)) : Prop :=
  ∃ th : ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → H.Normal → FixedFieldInfDelta H →+* M ka₁ K₁ l,
    (∀ H hH hN (x : FixedFieldInfDelta H), th H hH hN x ∈ FixedFieldInfDelta (partner al H)) ∧
    (∀ H hH hN, ∀ y ∈ FixedFieldInfDelta (partner al H), ∃ x : FixedFieldInfDelta H, th H hH hN x = y) ∧
    (∀ H hH hN V (x : FixedFieldInfDelta H), (x : M ka₂ K₂ l) ∈ V ↔ th H hH hN x ∈ be V) ∧
    (∀ H₁ H₂ h₁ h₂ n₁ n₂, H₁ ≤ H₂ → ∀ (x : FixedFieldInfDelta H₂) (y : FixedFieldInfDelta H₁),
      (x : M ka₂ K₂ l) = y → ∃ c, IsConstM c ∧ th H₁ h₁ n₁ y = c * th H₂ h₂ n₂ x) ∧
    (∀ (g : Gal ka₂ K₂ l) H hH hN (x y : FixedFieldInfDelta H), (y : M ka₂ K₂ l) = g x →
      ∃ c, IsConstM c ∧ al g (th H hH hN x) = c * th H hH hN y)

end G
end PadicSections

end
