import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.PointBound

noncomputable section

universe u

open Polynomial

namespace PadicSections
namespace H

variable {A : Type} [AddCommGroup A]

def HasGaloisHomothetyGeThree (D : JacobianGaloisData A) : Prop := ∀ m : ℕ, 1 ≤ m → ∃ (d : ℤ) (σ : TOm ≃ₐ[ℚ] TOm), 3 ≤ d ∧
  ∀ z : A, (∃ a : ℕ, (m * 19 ^ a) • z = 0) → D.act σ z = d • z

def HomothetyRigidityGeThree (D : JacobianGaloisData A) : Prop := ∀ d : ℤ, 3 ≤ d →
  {c | c ∈ testPts TOm ∧ ∃ c' ∈ testPts TOm, D.κ c' = d • D.κ c}.Finite

def TFixes (L : IntermediateField ℚ TOm) (σ : TOm ≃ₐ[ℚ] TOm) : Prop := ∀ x ∈ L, σ x = x

def TorsionFixedOverNumberField (D : JacobianGaloisData A) : Prop := ∀ m : ℕ, 1 ≤ m → ∃ L : IntermediateField ℚ TOm,
  FiniteDimensional ℚ L ∧ ∀ σ, TFixes L σ → ∀ z : A, m • z = 0 → D.act σ z = z

def HasGaloisScalarOnPrimaryTorsion (D : JacobianGaloisData A) : Prop := ∀ L : IntermediateField ℚ TOm, FiniteDimensional ℚ L →
  ∃ t : ℕ, 1 ≤ t ∧ ∀ e : ℤ, ∃ σ, TFixes L σ ∧
    ∀ z : A, (∃ a : ℕ, 19 ^ a • z = 0) → D.act σ z = (1 + 19 ^ t * e) • z

def tf : TOm[X] := X ^ 8 + 14 * X ^ 4 + 1

def VanishesToOrderAlongBranch (n : ℕ) (c : TOm × TOm) (α β : TOm[X]) : Prop :=
  ∃ Y : PowerSeries TOm, PowerSeries.constantCoeff Y = c.2 ∧
    Y ^ 2 = ((tf.comp (C c.1 + X) : TOm[X]) : PowerSeries TOm) ∧
    PowerSeries.X ^ n ∣ (((α.comp (C c.1 + X) : TOm[X]) : PowerSeries TOm) +
      ((β.comp (C c.1 + X) : TOm[X]) : PowerSeries TOm) * Y)

def AbelFunctionOfMultipleClass (D : JacobianGaloisData A) : Prop := ∀ d : ℕ, 3 ≤ d → ∀ c ∈ testPts TOm, c.2 ≠ 0 →
  ∀ c' ∈ testPts TOm, D.κ c' = (d : ℤ) • D.κ c →
  ∃ α β : TOm[X], (α ≠ 0 ∨ β ≠ 0) ∧ α.natDegree ≤ d + 1 ∧ β.natDegree + 3 ≤ d ∧
    VanishesToOrderAlongBranch (2 * d) c α β

def WronskianPointsFinite : Prop := ∀ d : ℕ, 3 ≤ d →
  {c | c ∈ testPts TOm ∧ c.2 ≠ 0 ∧ ∃ α β : TOm[X], (α ≠ 0 ∨ β ≠ 0) ∧ α.natDegree ≤ d + 1 ∧
    β.natDegree + 3 ≤ d ∧ VanishesToOrderAlongBranch (2 * d) c α β}.Finite

def FrobeniusRelationCharSeven : Prop := ∀ (R : Type) [CommRing R], (7 : R) = 0 → ∀ a x : R,
  (a ^ 8 + 14 * a ^ 4 + 1) * (x ^ 8 + 14 * x ^ 4 + 1) - ((a * x + 1) ^ 4) ^ 2 =
    (x ^ 7 - a) * (x - a ^ 7)

def quarticPolynomialAtFive {R : Type} [CommRing R] (a x : R) : R :=
  (a ^ 4 + 2) * x ^ 4 + a * x ^ 3 - 2 * a ^ 2 * x ^ 2 + a ^ 3 * x + 2 * a ^ 4 + 1

def FrobeniusRelationsCharFive : Prop := ∀ (R : Type) [CommRing R], (5 : R) = 0 → ∀ a x : R,
  (a ^ 8 + 14 * a ^ 4 + 1) * (x ^ 8 + 14 * x ^ 4 + 1) - quarticPolynomialAtFive a x ^ 2 =
    2 * (x ^ 5 - a) * (x - a) ^ 2 * (x - a ^ 5) ∧
  quarticPolynomialAtFive a a = a ^ 8 + 14 * a ^ 4 + 1 ∧ quarticPolynomialAtFive (a ^ 5) a = (a ^ 8 + 14 * a ^ 4 + 1) ^ 3

def HomothetyOfFixedTorsion : Prop := ∀ (A : Type) [AddCommGroup A] (D : JacobianGaloisData A), TorsionFixedOverNumberField D → HasGaloisScalarOnPrimaryTorsion D → HasGaloisHomothetyGeThree D

def RigidityOfAbelWronskian : Prop := ∀ (A : Type) [AddCommGroup A] (D : JacobianGaloisData A), AbelFunctionOfMultipleClass D → WronskianPointsFinite → HomothetyRigidityGeThree D

theorem levelSetsFinite_of_homothetyGeThree (D : JacobianGaloisData A) (hE : TEquiv D) (hH : HasGaloisHomothetyGeThree D) (hR : HomothetyRigidityGeThree D) : TZm D := by
  intro m hm
  obtain ⟨d, σ, hd, hσ⟩ := hH m hm
  refine (hR d hd).subset ?_
  rintro c ⟨hc, a, ha⟩
  refine ⟨hc, tAct σ c, tAct_mem σ c hc, ?_⟩
  rw [hE σ c hc]
  exact hσ _ ⟨a, ha⟩

def ExistsJacobianDataAbelCount : Prop := ∃ (A : Type) (_ : AddCommGroup A) (D : JacobianGaloisData A),
  TEquiv D ∧ TorsionFixedOverNumberField D ∧ HasGaloisScalarOnPrimaryTorsion D ∧ AbelFunctionOfMultipleClass D ∧ TCount D

theorem test_of_stages2 (hT : TransferStatement₂.{u}) (hH : HomothetyOfFixedTorsion) (hR : RigidityOfAbelWronskian) (hW : WronskianPointsFinite)
    (hJ : ExistsJacobianDataAbelCount) : TestCurveFinitePoints.{u} := by
  obtain ⟨A, _, D, hE, hF, hS, hA, hC⟩ := hJ
  exact hT (TestOm_of D (levelSetsFinite_of_homothetyGeThree D hE (hH A D hF hS) (hR A D hA hW)) hC)

end H
end PadicSections

end
