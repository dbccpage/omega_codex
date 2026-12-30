import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.HomothetyRigidity

noncomputable section

universe u

open Filter Topology

namespace PadicSections
namespace H

instance tFact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

variable {A : Type} [AddCommGroup A]

abbrev TCp : Type := PadicAlgCl 19

def TNearP (j : TOm →+* TCp) (X : TCp × TCp) (r : TOm × TOm) : Prop :=
  (‖X.1 - j r.1‖ < 1 ∧ ‖X.2 - j r.2‖ < 1) ∨
  (1 < ‖X.1‖ ∧ 1 < ‖j r.1‖ ∧ ‖X.2 / X.1 ^ 4 - j (r.2 / r.1 ^ 4)‖ < 1)

def ResidueTorsionUniformBound (D : JacobianGaloisData A) : Prop := ∀ (j : TOm →+* TCp) (R : Finset (TOm × TOm)),
  (↑R : Set (TOm × TOm)) ⊆ testPts TOm → ∃ m : ℕ, 1 ≤ m ∧ ∀ c ∈ testPts TOm,
    (∃ n : ℕ, 1 ≤ n ∧ n • D.κ c = 0) → (∃ r ∈ R, TNearP j (j c.1, j c.2) r) →
      ∃ a : ℕ, (m * 19 ^ a) • D.κ c = 0

def TLimOf (j : TOm →+* TCp) (X : TCp × TCp) : Prop :=
  ∃ L : IntermediateField ℚ TOm, FiniteDimensional ℚ L ∧ ∃ c : ℕ → TOm × TOm,
    Function.Injective c ∧ (∀ i, c i ∈ testPtsIn L) ∧
    Tendsto (fun i => (j (c i).1, j (c i).2)) atTop (𝓝 X)

def LimitPointIsAlgebraicTorsion (D : JacobianGaloisData A) : Prop := ∀ (j : TOm →+* TCp) (X : TCp × TCp), TLimOf j X →
  ∃ c ∈ testPts TOm, (j c.1, j c.2) = X ∧ ∃ n : ℕ, 1 ≤ n ∧ n • D.κ c = 0

def TChain5 : Prop := ∀ L : IntermediateField ℚ TOm, FiniteDimensional ℚ L →
  (testPtsIn L).Infinite → ∃ (j : TOm →+* TCp) (R : Finset (TOm × TOm)),
    (↑R : Set (TOm × TOm)) ⊆ testPts TOm ∧ ∀ N : ℕ, ∃ S : Finset (TCp × TCp), N ≤ S.card ∧
      ∀ X ∈ S, TLimOf j X ∧ ∃ r ∈ R, TNearP j X r

def CountOfChainAndReduction : Prop := ∀ (A : Type) [AddCommGroup A] (D : JacobianGaloisData A),
  TChain5 → LimitPointIsAlgebraicTorsion D → ResidueTorsionUniformBound D → TCount D

def ExistsJacobianDataLimitReduction : Prop := ∃ (A : Type) (_ : AddCommGroup A) (D : JacobianGaloisData A),
  TEquiv D ∧ TorsionFixedOverNumberField D ∧ HasGaloisScalarOnPrimaryTorsion D ∧ AbelFunctionOfMultipleClass D ∧ LimitPointIsAlgebraicTorsion D ∧ ResidueTorsionUniformBound D

theorem test_of_stages3 (hT : TransferStatement₂.{u}) (hH : HomothetyOfFixedTorsion) (hR : RigidityOfAbelWronskian) (hW : WronskianPointsFinite)
    (hC : CountOfChainAndReduction) (h5 : TChain5) (hJ : ExistsJacobianDataLimitReduction) : TestCurveFinitePoints.{u} := by
  obtain ⟨A, _, D, hE, hF, hS, hA, hL, hRs⟩ := hJ
  exact test_of_stages2 hT hH hR hW ⟨A, inferInstance, D, hE, hF, hS, hA, hC A D h5 hL hRs⟩

end H
end PadicSections

end
