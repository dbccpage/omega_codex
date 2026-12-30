import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical

def HasFinitePeriodicPoints {A : Type} (φ : Equiv.Perm A) : Prop := ∀ j : ℕ, 1 ≤ j → (fixedPoints ⇑(φ ^ j)).Finite
def fb {A Y : Type} (φ : Equiv.Perm A) (a : A → Y) (j : ℕ) (y : Y) : ℤ := ({x | (φ ^ j) x = x ∧ a x = y}.ncard : ℤ)
def DworkCongruentTo {R : Type} [CommRing R] (p : ℕ) (w : ℕ → R) (r : R) : Prop := ∀ j, 1 ≤ j → (p : R) ^ (padicValNat p j + 1) ∣ w j - r
def Rec {R : Type} [CommRing R] (w h : ℕ → R) : Prop :=
  h 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → (i : R) * h i = ∑ n ∈ Finset.Icc 1 i, w n * h (i - n)
def DworkCongruenceCriterion : Prop := ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R], (∀ (n : ℕ) (x : R), n ≠ 0 → (n : R) * x = 0 → x = 0) →
  ∀ w h : ℕ → R, Rec w h → ((∀ i, 1 ≤ i → (p : R) ∣ h i) ↔ DworkCongruentTo p w 0)
def FixedMultisetsWithWeights : Prop := ∀ (R A : Type) [CommRing R] (φ : Equiv.Perm A) (w : A → R), HasFinitePeriodicPoints φ →
  (∀ i, {m : Sym A i | m.map φ = m}.Finite) ∧ Rec (fun j => ∑ᶠ x ∈ fixedPoints ⇑(φ ^ j), ∏ t ∈ Finset.range j, w ((φ ^ t) x))
    fun i => ∑ᶠ m ∈ {m : Sym A i | m.map φ = m}, ((m : Multiset A).map w).prod
def AuxiliaryStatementEighteen : Prop := ∀ (R : Type) [CommRing R] (w w' h h' c : ℕ → R), Rec w h → Rec w' h' →
  (∀ i, ∑ n ∈ Finset.range (i + 1), c n * h' (i - n) = h i) → Rec (w - w') c
def SeriesRecursionDivisibility : Prop := ∀ p e N a : ℕ, p.Prime → a ≤ N → ∀ g h : ℕ → ℤ, Rec g h →
  (∀ n, 1 ≤ n → (p : ℤ) ^ (e + padicValNat p N.factorial) ∣ g n + a) →
  (p : ℤ) ^ e ∣ ∑ i ∈ Finset.range (N + 1), h i - if a = 0 then 1 else 0
def FixedPointSumPushforward : Prop := ∀ p : ℕ, p.Prime → ∀ (R Y : Type) [CommRing R] (φ : Equiv.Perm Y) (f : ℕ → Y → R), HasFinitePeriodicPoints φ →
  (∀ j y, (φ ^ j) y = y → f j (φ y) = f j y) → (∀ d y, 1 ≤ d → (φ ^ d) y = y → DworkCongruentTo p (fun j => f (d * j) y) 0) →
  DworkCongruentTo p (fun j => ∑ᶠ y ∈ fixedPoints ⇑(φ ^ j), f j y) 0
def AuxiliaryStatementTwentyFive : Prop := ∀ p D : ℕ, p.Prime → ∃ m, 1 ≤ m ∧ ∀ P : Polynomial ℤ, P.Monic → P.natDegree ≤ D → ∃ s : ℕ → ℤ,
  (∀ j, (s j : ℂ) = ((P.map (Int.castRingHom ℂ)).roots.map (· ^ j)).sum) ∧ ∀ c, 1 ≤ c → DworkCongruentTo p (fun j => s (j * (m * c)))
    ((P.natDegree : ℤ) - (P.map (Int.castRingHom (ZMod p))).natTrailingDegree)
def ExteriorPowerEigenvalues : Prop := ∀ p : ℕ, p.Prime → ∀ (k Y A B : Type) [Field k] [CharP k p] (φ : Equiv.Perm Y) (α : Equiv.Perm A)
  (β : Equiv.Perm B) (a : A → Y) (b : B → Y) (w : Y → k) (S : Set Y), HasFinitePeriodicPoints φ → HasFinitePeriodicPoints α → HasFinitePeriodicPoints β → (∀ x, a (α x) = φ (a x)) →
  (∀ x, b (β x) = φ (b x)) → (∀ d y, 1 ≤ d → (φ ^ d) y = y →
    DworkCongruentTo p (fun j => fb α a (d * j) y - fb β b (d * j) y) (if y ∈ S then 1 else 0)) →
  weightedOrbitZeta α (w ∘ a) = weightedOrbitZeta β (w ∘ b) * weightedOrbitZeta φ fun y => if y ∈ S then w y else 0
def UniformCurveOfDworkCriterion : Prop := DworkCongruenceCriterion → AuxiliaryStatementEighteen → AuxiliaryStatementTwentyFive
def ExteriorPowerOfDworkCriterion : Prop := DworkCongruenceCriterion → AuxiliaryStatementEighteen → FixedMultisetsWithWeights → FixedPointSumPushforward → ExteriorPowerEigenvalues

end FixedPointSeriesCongruence
end G
end PadicSections
