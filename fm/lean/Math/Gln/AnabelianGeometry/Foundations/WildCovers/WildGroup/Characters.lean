import Mathlib

namespace PadicSections
namespace Y

section S7Char
variable {P M : Type} [Group P] [CommGroup M] {d : ℕ}

def ExponentSupport (n : Fin d → ℤ) : Finset (Fin d) := Finset.univ.filter fun i => n i ≠ 0

def CharacterPowerProduct (κ : Fin d → P →* M) (n : Fin d → ℤ) (σ : P) : M := ∏ i, κ i σ ^ n i

def FourCharacterProductNontrivial (q : ℕ) (κ : Fin d → P →* M) : Prop :=
  ∀ n : Fin d → ℤ, (ExponentSupport n).card ≤ 4 → (∃ i, ¬ (q : ℤ) ∣ n i) → ∃ σ : P, CharacterPowerProduct κ n σ ≠ 1

def CharacterUnitPowersDistinct (q m : ℕ) (κ : Fin d → P →* M) : Prop :=
  ∀ j : ZMod (q ^ m), IsUnit j → ∀ i i' : Fin d, i ≠ i' →
    ∃ σ : P, (κ i σ) ^ j.val ≠ (κ i' σ) ^ j.val

def CharacterPowerNeTripleProduct (q : ℕ) (κ : Fin d → P →* M) : Prop :=
  ∀ (i : Fin d) (j : ℤ), ¬ (q : ℤ) ∣ j → ∀ (ik : Fin 3 → Fin d) (jk : Fin 3 → ℤ),
    (q : ℤ) ∣ ∑ k, jk k → ∃ σ : P, κ i σ ^ j ≠ ∏ k, κ (ik k) σ ^ jk k

def CharacterOrderGtPrimePow (q s : ℕ) (κ : Fin d → P →* M) : Prop :=
  ∀ i, ∃ σ : P, κ i σ ^ (q ^ s) ≠ 1

def CharacterKummerBound (q : ℕ) [Fact q.Prime] (κ : Fin d → P →* M) (x : Fin d → ℂ_[q]) (B : ℤ) : Prop :=
  ∀ n : Fin d → ℤ, (∀ σ, CharacterPowerProduct κ n σ = 1) → ‖∑ i, (n i : ℂ_[q]) * x i‖ ≤ (q : ℝ) ^ (-B)

end S7Char

def FourTermCombinationLowerBound (q : ℕ) [Fact q.Prime] {d : ℕ} (x : Fin d → ℂ_[q]) (c : ℤ) : Prop :=
  ∀ n : Fin d → ℤ, (ExponentSupport n).card ≤ 4 → (∃ i, ¬ (q : ℤ) ∣ n i) →
    (q : ℝ) ^ (-c) < ‖∑ i, (n i : ℂ_[q]) * x i‖

def PrimitiveCombinationLowerBound : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (d : ℕ) (x : Fin d → ℂ_[q]),
    (∀ I : Finset (Fin d), I.card ≤ 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) →
    ∃ c : ℤ, FourTermCombinationLowerBound q x c

def IndependentAtMostFourOfFour : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (d : ℕ) (x : Fin d → ℂ_[q]), 4 ≤ d →
    (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) →
    ∀ I : Finset (Fin d), I.card ≤ 4 → LinearIndependent ℚ_[q] (fun i : I => x i)

def KummerCharacterOrderLowerBound : Prop :=
  ∀ (P M : Type) [Group P] [CommGroup M] (q : ℕ) [Fact q.Prime] (d : ℕ)
    (κ : Fin d → P →* M) (x : Fin d → ℂ_[q]) (B c : ℤ) (s : ℕ),
    FourTermCombinationLowerBound q x c → CharacterKummerBound q κ x B → (s : ℤ) + c ≤ B → CharacterOrderGtPrimePow q s κ

def SecondCharacterConditionOfNontrivial : Prop :=
  ∀ (P M : Type) [Group P] [CommGroup M] (d q m : ℕ) (κ : Fin d → P →* M),
    q.Prime → 1 ≤ m → FourCharacterProductNontrivial q κ → CharacterUnitPowersDistinct q m κ

def FirstCharacterConditionOfNontrivial : Prop :=
  ∀ (P M : Type) [Group P] [CommGroup M] (d q : ℕ) (κ : Fin d → P →* M),
    FourCharacterProductNontrivial q κ → CharacterPowerNeTripleProduct q κ

def CharacterValueOrderCondition : Prop :=
  ∀ (P Ω : Type) [Group P] [CommRing Ω] (d q m s p : ℕ) (κ : Fin d → P →* Ωˣ),
    q.Prime → s < m → (∀ i σ, κ i σ ^ (q ^ m) = 1) → CharacterOrderGtPrimePow q s κ →
    3 ≤ orderOf (p : ZMod (q ^ (s + 1))) →
    ∀ (i : Fin d) (j : ZMod (q ^ m)), IsUnit j → ∃ (σ : P) (r : ℕ),
      IsPrimitiveRoot (((κ i σ ^ j.val : Ωˣ)) : Ω) (q ^ r) ∧ 3 ≤ orderOf (p : ZMod (q ^ r))

def OrderModPrimePowerGeThree : Prop :=
  ∀ (p q : ℕ), q.Prime → 2 ≤ p → ¬ q ∣ p →
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 3 ≤ orderOf (p : ZMod (q ^ k))

theorem fourCharacterProductNontrivial_of_kummerBound {P M : Type} [Group P] [CommGroup M] {q : ℕ} [Fact q.Prime] {d : ℕ}
    {κ : Fin d → P →* M} {x : Fin d → ℂ_[q]} {B c : ℤ} (hc : FourTermCombinationLowerBound q x c)
    (hk : CharacterKummerBound q κ x B) (hB : c ≤ B) : FourCharacterProductNontrivial q κ := by
  intro n hs hq
  by_contra h
  push Not at h
  have h1 := hk n h
  have h2 := hc n hs hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have h3 : (q : ℝ) ^ (-B) ≤ (q : ℝ) ^ (-c) := zpow_le_zpow_right₀ hq1 (by omega)
  linarith

end Y
end PadicSections
