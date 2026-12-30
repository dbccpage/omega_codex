import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameReduction
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

variable (ka K) in
def SelmerUnitSubgroup (M : Finset (B.HPlace ka K)) (n : ℕ) : Subgroup Kˣ where
  carrier := {h | ∃ D : B.HDiv ka K, B.IsDivOf ka K (h : K) D ∧ ∀ v, v ∉ M → (n : ℤ) ∣ D v}
  one_mem' := ⟨0, fun V t _ => by simp, fun v _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨D, hD, hDn⟩ ⟨E, hE, hEn⟩
    refine ⟨D + E, fun V t ht => ?_, fun v hv => ?_⟩
    · rw [Units.val_mul, map_mul, hD V t ht, hE V t ht, Finsupp.add_apply,
        zpow_add₀ (B.Voc_unif_ne_zero V ht)]
    · exact dvd_add (hDn v hv) (hEn v hv)
  inv_mem' := by
    rintro a ⟨D, hD, hDn⟩
    refine ⟨-D, fun V t ht => ?_, fun v hv => ?_⟩
    · rw [Units.val_inv_eq_inv_val, map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
    · simpa using hDn v hv

variable (K) in
def NthPowerSubgroup (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

variable (ka K) in
abbrev KummerSelmerGroup (M : Finset (B.HPlace ka K)) (n : ℕ) : Type :=
  SelmerUnitSubgroup ka K M n ⧸ (NthPowerSubgroup K n).subgroupOf (SelmerUnitSubgroup ka K M n)

variable (ka K) in
abbrev PicZeroModN (n : ℕ) : Type :=
  B.PicardZero ka K ⧸ (zsmulAddGroupHom (n : ℤ) : B.PicardZero ka K →+ B.PicardZero ka K).range

def HeckeCharacterCountUpperBound : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), HasEnoughConstants (ka := ka) p M n →
    (HeckeCharacterSet l M n).Finite ∧
      Nat.card (HeckeCharacterSet l M n) ≤ n * Nat.card (PicZeroModN ka K n) * n ^ (M.card - 1)

def SelmerGroupCardLowerBound : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), HasEnoughConstants (ka := ka) p M n →
    Finite (KummerSelmerGroup ka K M n) ∧
      n * Nat.card (B.Pic0Tors ka K n) * n ^ (M.card - 1) ≤ Nat.card (KummerSelmerGroup ka K M n)

def KummerSelmerInjection : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), HasEnoughConstants (ka := ka) p M n →
    (GaloisCharacterSet l M n).Finite → Nat.card (KummerSelmerGroup ka K M n) ≤ Nat.card (GaloisCharacterSet l M n)

end FunctionFieldLFunctionRoots
end G
end PadicSections
