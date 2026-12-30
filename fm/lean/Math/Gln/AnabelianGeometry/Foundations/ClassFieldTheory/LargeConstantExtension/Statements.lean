import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ConstExtPlacesOverDegreeOne : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)),
    ∃ f0 : ℕ, 0 < f0 ∧ ∀ f : ℕ, 0 < f → f0 ∣ f →
    ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∀ (w : B.HPlace ka1 K1) (v : B.HPlace ka K), v ∈ M → PlaceLiesOver₄ w v → w.deg = 1

def ConstExtExistsDegreeOnePlace : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x0 : B.HPlace ka K), x0.deg = 1 → ∀ f : ℕ, 0 < f →
    ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∃ w : B.HPlace ka1 K1, PlaceLiesOver₄ w x0 ∧ w.deg = 1

def ConstExtPlacesCongrModMultiple : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), 0 < n → ¬ p ∣ n →
    ∃ f0 : ℕ, 0 < f0 ∧ ∀ f : ℕ, 0 < f → f0 ∣ f →
    ∀ (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
    ∀ (P P' : B.HPlace ka1 K1) (v v' : B.HPlace ka K), v ∈ M → v' ∈ M → PlaceLiesOver₄ P v →
      PlaceLiesOver₄ P' v' → ∃ (D Da : B.HDiv ka1 K1) (a : K1), a ≠ 0 ∧ B.IsDivOf ka1 K1 a Da ∧
        Finsupp.single P 1 - Finsupp.single P' 1 = (n : ℤ) • D + Da

theorem dvd_card_pow_totient_mul_sub_one (p : ℕ) (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p]
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (m : ℕ) :
    n ∣ Nat.card ka ^ (n.totient * m) - 1 := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  have hcop : Nat.Coprime (Nat.card ka) n := by
    rw [hq]; exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
  have h1 : Nat.card ka ^ (n.totient * m) ≡ 1 [MOD n] := by
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop).pow m
  have hpos : 1 ≤ Nat.card ka ^ (n.totient * m) :=
    Nat.one_le_pow _ _ (Nat.card_pos)
  exact (Nat.modEq_iff_dvd' hpos).1 h1.symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
