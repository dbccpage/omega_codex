import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.Ops
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem star_eq_inv (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : star (g.1 : (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))ˣ) = g.1⁻¹ := by
  have h : star (g.1 : (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))ˣ) * g.1 = 1 := g.2
  exact eq_inv_of_mul_eq_one_left h

theorem unitary_integral_conjPlace (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w : Pl k) (h : prW w g.1 ∈ Z.K w) :
    prW (cP w) g.1 ∈ Z.K (cP w) := by
  have := Z.K_star w g.1 h
  rw [star_eq_inv, map_inv] at this
  exact (Subgroup.inv_mem_iff _).1 this

theorem unitary_integral_conjPlace_iff (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w : Pl k) :
    prW (cP w) g.1 ∈ Z.K (cP w) ↔ prW w g.1 ∈ Z.K w := by
  refine ⟨fun h => ?_, unitary_integral_conjPlace Z g w⟩
  have := unitary_integral_conjPlace Z g (cP w) h
  rwa [UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self] at this

theorem congruenceSubgroup_le_integral (w : Pl k) (N m : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  unfold UnitaryTraceFormula.PrincipalCongruenceSubgroup₆
  rw [Subgroup.closure_le]
  intro g hg
  exact hg.1

theorem integral_of_level₂ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (hc : cP w₁ ≠ w₁) {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}
    (hu : IsInUnitaryLevel Z w₁ h₁ u) (w : Pl k) : prW w u.1 ∈ Z.K w := by
  have h1 : prW w₁ u.1 ∈ Z.K w₁ := (Z.K_spl w₁ h₁ _).2 (congruenceSubgroup_le_integral w₁ _ 2 hu.2)
  by_cases e1 : w = w₁
  · subst e1; exact h1
  by_cases e2 : w = cP w₁
  · subst e2; exact unitary_integral_conjPlace Z u w₁ h1
  exact hu.1 w e1 e2

def levelSubgroup₂ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) where
  carrier := {u | IsInUnitaryLevel Z w₁ h₁ u}
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun w e1 e2 => ?_, ?_⟩
    · show prW w (a.1 * b.1) ∈ Z.K w
      rw [map_mul]; exact mul_mem (ha.1 w e1 e2) (hb.1 w e1 e2)
    · show Z.gl h₁ (prW w₁ (a.1 * b.1)) ∈ _
      rw [map_mul, map_mul]; exact mul_mem ha.2 hb.2
  one_mem' := by
    refine ⟨fun w _ _ => ?_, ?_⟩
    · show prW w (1 : (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))ˣ) ∈ Z.K w
      rw [map_one]; exact one_mem _
    · show Z.gl h₁ (prW w₁ (1 : (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))ˣ)) ∈ _
      rw [map_one, map_one]; exact one_mem _
  inv_mem' := by
    intro a ha
    refine ⟨fun w e1 e2 => ?_, ?_⟩
    · show prW w (a.1⁻¹) ∈ Z.K w
      rw [map_inv]; exact inv_mem (ha.1 w e1 e2)
    · show Z.gl h₁ (prW w₁ (a.1⁻¹)) ∈ _
      rw [map_inv, map_inv]; exact inv_mem ha.2

theorem mem_levelSubgroup₃ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    u ∈ levelSubgroup₂ Z w₁ h₁ ↔ IsInUnitaryLevel Z w₁ h₁ u := Iff.rfl

end ArtinAllFieldsProofs.ResidualEigenfunction.Ops
