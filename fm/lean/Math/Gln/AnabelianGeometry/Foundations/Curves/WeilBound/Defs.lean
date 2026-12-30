import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement

namespace PadicSections
namespace G
namespace WeilBoundSetting

open B

structure Frob (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ) (s : ConstantPreservingAut₃ k L) :
    Prop where
  prime : p.Prime
  closed : IsAlgClosed k
  char : CharP k p
  existsPowPrimePowEqSelf : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x
  fun_field : IsFunField k L
  genus : IsGenus k L g
  d_pos : 1 ≤ d
  const : ∀ c : k, s.σ (algebraMap k L c) = algebraMap k L (c ^ (p ^ d))
  orb : ∀ x : L, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def PlacesFixedByIterate (s : ConstantPreservingAut₃ k L) (j : ℕ) : Set (HPlace k L) := {V | (HPlace.push s)^[j] V = V}

def FixedDegreeZeroClasses (s : ConstantPreservingAut₃ k L) (j : ℕ) : Set (Pic k L) :=
  {x | x ∈ Set.range (fun D : DegreeZeroDivisors k L => (QuotientAddGroup.mk (D : HDiv k L) : Pic k L)) ∧
    (Pic.push s)^[j] x = x}

noncomputable def complexRoots (P : Polynomial ℤ) : Multiset ℂ := (P.map (Int.castRingHom ℂ)).roots

def pic0Set (k L : Type) [Field k] [Field L] [Algebra k L] : Set (Pic k L) :=
  Set.range (fun D : DegreeZeroDivisors k L => (QuotientAddGroup.mk (D : HDiv k L) : Pic k L))

def TorsionActionCharpoly (p g : ℕ) (s : ConstantPreservingAut₃ k L) (P : Polynomial ℤ) : Prop :=
  ∀ (l c : ℕ), l.Prime → l ≠ p → 1 ≤ c → ∀ (x : Fin (2 * g) → Pic k L)
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
    (∀ i, x i ∈ pic0Set k L ∧ (l ^ c : ℕ) • x i = 0) →
    (∀ a : Fin (2 * g) → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i) →
    (∀ y ∈ pic0Set k L, (l ^ c : ℕ) • y = 0 → ∃ a : Fin (2 * g) → ℤ, y = ∑ i, a i • x i) →
    (∀ j, Pic.push s (x j) = ∑ i, M i j • x i) →
    (M.map (Int.cast : ℤ → ZMod (l ^ c))).charpoly = P.map (Int.castRingHom (ZMod (l ^ c)))

def Cnt (Q : ℕ) (s : ConstantPreservingAut₃ k L) (P : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → (PlacesFixedByIterate s j).Finite ∧
    (((PlacesFixedByIterate s j).ncard : ℕ) : ℂ) = (Q : ℂ) ^ j + 1 - ((complexRoots P).map (· ^ j)).sum ∧
    (FixedDegreeZeroClasses s j).Finite ∧ (((FixedDegreeZeroClasses s j).ncard : ℕ) : ℂ) = ((complexRoots P).map (fun α => 1 - α ^ j)).prod

def Concl (s : ConstantPreservingAut₃ k L) (p g d : ℕ) : Prop :=
  ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * g ∧ (∀ α ∈ complexRoots P, ‖α‖ ^ 2 = ((p ^ d : ℕ) : ℝ)) ∧
    Cnt (p ^ d) s P ∧ TorsionActionCharpoly p g s P

end WeilBoundSetting

open B WeilBoundSetting

def AuxiliaryStatementTwentyEight : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s → Concl s p g d

def FixedPlaceUpperBound : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∀ r e : ℕ, r = p ^ e → p ^ d = r ^ 2 → g ^ 2 + 3 * g + 1 < r →
    (PlacesFixedByIterate s 1).Finite ∧ (PlacesFixedByIterate s 1).ncard ≤ r ^ 2 + (2 * g + 1) * r

def FixedPlaceTwoSidedBoundOfUpperBound : Prop := FixedPlaceUpperBound → ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L]
  (g d : ℕ) (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∃ a : ℕ, 1 ≤ a ∧ ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
    |(((PlacesFixedByIterate s (a * j)).ncard : ℕ) : ℝ) - ((p ^ d : ℕ) : ℝ) ^ (a * j)| ≤
      C * Real.sqrt ((p ^ d : ℕ) : ℝ) ^ (a * j)

def W1CountLeaf : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * g ∧
    (complexRoots P).prod = (((p ^ d) ^ g : ℕ) : ℂ) ∧ Cnt (p ^ d) s P

def CharpolyOnPicZeroTorsionOfTraceFormula : Prop := FrobeniusTraceFormula.TraceFormulaModPrimePower → ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L]
  (g d : ℕ) (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∀ P : Polynomial ℤ, P.Monic → P.natDegree = 2 * g →
    (∀ α ∈ complexRoots P, ‖α‖ ^ 2 = ((p ^ d : ℕ) : ℝ)) → Cnt (p ^ d) s P → TorsionActionCharpoly p g s P

def RootBoundOfPowerSumBound : Prop := ∀ (Q : ℝ), 0 < Q → ∀ (zs : Multiset ℂ) (a : ℕ), 1 ≤ a → ∀ C : ℝ,
  (∀ j : ℕ, 1 ≤ j → ‖(zs.map (· ^ (a * j))).sum‖ ≤ C * Real.sqrt Q ^ (a * j)) →
    ∀ z ∈ zs, ‖z‖ ≤ Real.sqrt Q

def NormSqEqOfNormProdEq : Prop := ∀ (Q : ℝ), 0 < Q → ∀ (zs : Multiset ℂ) (n : ℕ), Multiset.card zs = 2 * n →
  (∀ z ∈ zs, ‖z‖ ≤ Real.sqrt Q) → ‖zs.prod‖ = Q ^ n → ∀ z ∈ zs, ‖z‖ ^ 2 = Q

end G
end PadicSections

namespace PadicSections
namespace G

open B WeilBoundSetting

end G
end PadicSections
