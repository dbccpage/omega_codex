import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.Main

universe u

noncomputable section

namespace PadicSections
namespace H

abbrev TOm : Type := AlgebraicClosure ℚ

def tAct (σ : TOm ≃ₐ[ℚ] TOm) (q : TOm × TOm) : TOm × TOm := (σ q.1, σ q.2)

def testPtsIn (L : IntermediateField ℚ TOm) : Set (TOm × TOm) :=
  {q | q ∈ testPts TOm ∧ q.1 ∈ L ∧ q.2 ∈ L}

structure JacobianGaloisData (A : Type) [AddCommGroup A] where
  κ : TOm × TOm → A
  act : (TOm ≃ₐ[ℚ] TOm) →* AddMonoid.End A

variable {A : Type} [AddCommGroup A]

def JacobianGaloisData.TorsionClassPoints (D : JacobianGaloisData A) (m : ℕ) : Set (TOm × TOm) :=
  {c | c ∈ testPts TOm ∧ ∃ a : ℕ, (m * 19 ^ a) • D.κ c = 0}

def TEquiv (D : JacobianGaloisData A) : Prop := ∀ (σ : TOm ≃ₐ[ℚ] TOm) (q : TOm × TOm), q ∈ testPts TOm →
  D.κ (tAct σ q) = D.act σ (D.κ q)

def HasGaloisHomothety (D : JacobianGaloisData A) : Prop := ∀ m : ℕ, 1 ≤ m → ∃ (d : ℤ) (σ : TOm ≃ₐ[ℚ] TOm), 1 < d ∧
  ∀ z : A, (∃ a : ℕ, (m * 19 ^ a) • z = 0) → D.act σ z = d • z

def HomothetyRigidity (D : JacobianGaloisData A) : Prop := ∀ d : ℤ, 1 < d →
  {c | c ∈ testPts TOm ∧ ∃ c' ∈ testPts TOm, D.κ c' = d • D.κ c}.Finite

def TZm (D : JacobianGaloisData A) : Prop := ∀ m : ℕ, 1 ≤ m → (D.TorsionClassPoints m).Finite

def TCount (D : JacobianGaloisData A) : Prop := ∀ L : IntermediateField ℚ TOm, FiniteDimensional ℚ L →
  (testPtsIn L).Infinite → ∃ m : ℕ, 1 ≤ m ∧
    ∀ N : ℕ, ∃ S : Finset (TOm × TOm), N ≤ S.card ∧ (↑S : Set (TOm × TOm)) ⊆ D.TorsionClassPoints m

def TestOm : Prop := ∀ L : IntermediateField ℚ TOm, FiniteDimensional ℚ L →
  (testPtsIn L).Finite

def TransferStatement₂ : Prop := TestOm → TestCurveFinitePoints.{u}

def ExistsJacobianData : Prop := ∃ (A : Type) (_ : AddCommGroup A) (D : JacobianGaloisData A), TEquiv D ∧ HasGaloisHomothety D ∧ HomothetyRigidity D ∧ TCount D

end H
end PadicSections

end
