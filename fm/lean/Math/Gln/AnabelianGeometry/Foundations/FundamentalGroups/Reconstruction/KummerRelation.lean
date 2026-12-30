import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.SubgroupTowers

noncomputable section

namespace PadicSections
namespace G

section Kum
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsPrimitiveRootSystem {ka K : Type} [Finite ka] [Field K] (l : ℕ) (z : ℕ → M ka K l) : Prop :=
  ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a

def PrimePowerKummerRelation (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (S : Subgroup (Gal ka₂ K₂ l)) (a : ℕ) (f : M ka₂ K₂ l) (f' : M ka₁ K₁ l) : Prop :=
  f ≠ 0 ∧ f' ≠ 0 ∧ ∀ g ∈ S, ∀ (y : M ka₂ K₂ l) (y' : M ka₁ K₁ l), y ^ (l ^ a) = f →
    y' ^ (l ^ a) = f' → ∀ i : ℕ, g y = z a ^ i * y → al g y' = z' a ^ i * y'

def IsTowerLevel {ka K : Type} [Finite ka] [Field K] {l : ℕ} (S : Subgroup (Gal ka K l)) : Prop :=
  IsOpenSub S ∨ ∃ H, IsOpenSub H ∧ S = H ⊓ Delta ka K l

def KummerRelationProps (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l) :
    Prop :=
  IsPrimitiveRootSystem l z ∧ IsPrimitiveRootSystem l z' ∧
  ∀ S : Subgroup (Gal ka₂ K₂ l), IsTowerLevel S → ∀ a : ℕ,
    (∀ f ∈ Fix S, f ≠ 0 → ∃ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f' ∈ Fix (partner al S), f' ≠ 0 → ∃ f ∈ Fix S, PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ f₁ f₂ f₁' f₂', PrimePowerKummerRelation al z z' S a f₁ f₁' → PrimePowerKummerRelation al z z' S a f₂ f₂' →
      PrimePowerKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')) ∧
    (∀ f ∈ Fix S, ∀ f' ∈ Fix (partner al S), PrimePowerKummerRelation al z z' S a f f' →
      ((∃ c ∈ Fix S, c ^ (l ^ a) = f) ↔ (∃ c' ∈ Fix (partner al S), c' ^ (l ^ a) = f'))) ∧
    (∀ f f', PrimePowerKummerRelation al z z' S (a + 1) f f' → PrimePowerKummerRelation al z z' S a f f') ∧
    (∀ ga : Gal ka₂ K₂ l, ActsAs ka₂ K₂ l ga 1 → conjSub ga S = S → ∀ f f',
      PrimePowerKummerRelation al z z' S a f f' → PrimePowerKummerRelation al z z' S a (ga f) (al ga f'))

end Kum

section Places
variable {F : Type} [Field F]

def HasOrderAtValuationSubring (V : ValuationSubring F) (f : F) (m : ℤ) : Prop :=
  ∃ t : F, V.valuation t < 1 ∧ (∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) ∧
    V.valuation f = V.valuation t ^ m

variable (F) in
abbrev ValuationDivisor₂ : Type := ValuationSubring F →₀ ℤ

def valuationSubringDivisorDegree (D : ValuationDivisor₂ F) : ℤ := D.sum fun _ m => m

def IsPrincipalValuationDivisor₂ (D : ValuationDivisor₂ F) : Prop :=
  D ⊤ = 0 ∧ ∃ f : F, f ≠ 0 ∧ ∀ V : ValuationSubring F, V ≠ ⊤ → HasOrderAtValuationSubring V f (D V)

variable (F) in
def TorsionDegreeZeroDivisor (p : ℕ) : Type := {D : ValuationDivisor₂ F // D ⊤ = 0 ∧ valuationSubringDivisorDegree D = 0 ∧ IsPrincipalValuationDivisor₂ ((p : ℤ) • D)}

variable (F) in
def valuationPicZeroTorsionCard (p : ℕ) : ℕ := Nat.card (Quot fun D E : TorsionDegreeZeroDivisor F p => IsPrincipalValuationDivisor₂ (D.1 - E.1))

end Places

def restrictValuationSubring {ka K : Type} [Finite ka] [Field K] {l : ℕ} (E : IntermediateField K (M ka K l))
    (V : ValuationSubring (M ka K l)) : ValuationSubring E :=
  V.comap E.val.toRingHom

def galoisImageValuationSubring {ka K : Type} [Finite ka] [Field K] {l : ℕ} (g : Gal ka K l)
    (V : ValuationSubring (M ka K l)) : ValuationSubring (M ka K l) :=
  V.comap g.symm.toAlgHom.toRingHom

end G
end PadicSections

end
