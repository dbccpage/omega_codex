import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ Matrix

def IsFixedDivisor {X : Type} (σ : Equiv.Perm X) (D : X →₀ ℕ) : Prop := ∀ x, D (σ x) = D x
def tv {X K : Type} [CommRing K] (τ : X → K) (D : X →₀ ℕ) : K := D.prod fun x k => τ x ^ k
noncomputable def an {X K : Type} [CommRing K] (σ : Equiv.Perm X) (τ : X → K) (n : ℕ) : K := ∑ᶠ D ∈ {D | IsFixedDivisor σ D ∧ (D.sum fun _ k => k) = n}, tv τ D
def PermutationZetaEulerProduct : Prop := ∀ (X K : Type) [CommRing K] (σ : Equiv.Perm X) (τ : X → K), (∀ j : ℕ, 1 ≤ j → {x | (σ ^ j) x = x}.Finite) →
  an σ τ 0 = 1 ∧ ∀ n : ℕ, {D | IsFixedDivisor σ D ∧ (D.sum fun _ k => k) = n}.Finite ∧ n * an σ τ n =
    ∑ j ∈ Finset.Icc 1 n, (∑ᶠ x ∈ {x | (σ ^ j) x = x}, ∏ i ∈ Finset.range j, τ ((σ ^ i) x)) * an σ τ (n - j)
def MatrixTraceNewtonIdentities : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (a : ℕ → K), a 0 = 1 →
  (∀ n : ℕ, n * a n = -∑ j ∈ Finset.Icc 1 n, (B ^ j).trace * a (n - j)) → ∀ n, a n = B.charpolyRev.coeff n
def EffectiveLinearlyEquivalent {k L : Type} [Field k] [Field L] [Algebra k L] (D D' : HPlace k L →₀ ℕ) : Prop :=
  ∃ (f : L) (E : HDiv k L), f ≠ 0 ∧ IsDivOf k L f E ∧ ∀ y, E y = (D y : ℤ) - D' y
def TowerFrobeniusReciprocity : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Q m : ℕ) (ph : twT C.k C.L C.A l ∅ ≃+* twT C.k C.L C.A l ∅), twHypS (∅ : Set (HPlace C.k C.L)) → twFrob Q ph → l ^ m ∣ Q - 1 →
  ∀ χ : towerGaloisGroup₂ C.k C.L C.A l ∅ →* Kb l, IsOpen (MonoidHom.mker χ : Set (towerGaloisGroup₂ C.k C.L C.A l ∅)) → (∀ s, χ s ^ l ^ m = 1) → (∀ s s', twIsConj ph s s' → χ s' = χ s) →
  ∀ (σ : Equiv.Perm (HPlace C.k C.L)) (W : HPlace C.k C.L → towerPlace C.k C.L C.A l ∅) (γ : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l ∅),
    (∀ y, CurveTraceFormula.lies (W y) y ∧ ∀ a, γ y (ph a) ∈ (W (σ y)).1 ↔ a ∈ (W y).1) →
    ∀ D D', IsFixedDivisor σ D → IsFixedDivisor σ D' → EffectiveLinearlyEquivalent D D' → tv (fun y => χ (γ y)) D = tv (fun y => χ (γ y)) D'
open Classical in
def AuxiliaryStatementSix : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → IsFunField k L → ∀ (f h : L) (n : ℕ) (D D' : HPlace k L →₀ ℕ)
  (E : HDiv k L) (v : HPlace k L → k), f ∉ Set.range (algebraMap k L) → IsDivOf k L f (D.mapRange (↑) rfl - D'.mapRange (↑) rfl) →
  Disjoint D.support D'.support → h ≠ 0 → IsDivOf k L h (n • E) → (∀ y ∈ D.support ∪ D'.support, v y ≠ 0 ∧ GenusOneLevelSubgroup.ValIs y h (some (v y))) →
  ∀ w : HPlace k L → k, (∀ y ∈ E.support, GenusOneLevelSubgroup.ValIs y f (some (w y))) → 1 ≤ n →
    tv v D = tv v D' * (E.prod fun y e => w y ^ e) ^ n
def TopCoefficientDivisible : Prop := ∀ (l : ℕ) [Fact l.Prime] (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k →
  IsFunField k L → ∀ (g d N : ℕ) (th : L ≃+* L) (σ : Equiv.Perm (HPlace k L)) (τ : HPlace k L → Kb l), IsGenus k L g → 2 ≤ g → 1 ≤ d →
  (∀ c : k, th (algebraMap k L c) = algebraMap k L c ^ ringChar k ^ d) → (∀ a, {b | ∃ m : ℕ, (⇑th)^[m] a = b}.Finite) →
  (∀ y a, th a ∈ (σ y).1 ↔ a ∈ y.1) → (∀ j : ℕ, 1 ≤ j → {y | (σ ^ j) y = y}.Finite) → 1 ≤ N → (∀ y, τ y ^ N = 1) →
  (∀ D D', IsFixedDivisor σ D → IsFixedDivisor σ D' → EffectiveLinearlyEquivalent D D' → tv τ D = tv τ D') → an σ τ (4 * g - 4) = 0 →
    ∃ b : Kb l, IsIntegral ℤ b ∧ an σ τ (2 * g - 2) = ((ringChar k ^ d : ℕ) : Kb l) ^ (g - 1) * b
def RcOf : Prop := AuxiliaryStatementSix → TowerFrobeniusReciprocity

end Kal
end G
end PadicSections
