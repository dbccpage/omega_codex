import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Assembly
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.SimplePolePowers

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

def PolynomialDescriptionOfConditions : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F],
  IsOddCharFunctionField p k F → ExactFormBihomogeneousLocus k F p

def GeneralReducedMembers : Prop := ∀ p : ℕ, GeneralReducedMember p

def RiemannRochSpaceZeroRankOne : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F],
  IsOddCharFunctionField p k F → Module.finrank k (LSp (0 : HDiv k F)) = 1

section Aux
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem coe_sum_smul_basis_eq_JLin {G : HDiv k F} {N : ℕ} (b : Module.Basis (Fin N) k (LSp G)) (x : Fin N → k) :
    ((∑ i, x i • b i : LSp G) : F) = LinearSystemMember (fun j => (b j : F)) x := by
  simp [LinearSystemMember, Algebra.smul_def]

theorem mem_riemannRochSpace_of_isDivOf_add_nonneg {G E : HDiv k F} {f : F} (hf : IsDivOf k F f E) (h : 0 ≤ E + G) :
    f ∈ LSp G := by
  apply Submodule.subset_span
  intro V t ht
  rw [hf V t ht]
  apply zpow_anti _ (Voc_unif_ne_zero V ht) ht.1.le
  have := h V
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem isDivOf_one_zero₅ : IsDivOf k F (1 : F) 0 := fun V t _ => by simp

theorem eval_bind_sumElim_X_one {N : ℕ} (h : MvPolynomial (Fin N ⊕ Fin 1) k) (x : Fin N → k) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun _ => 1)) h) =
      MvPolynomial.eval (Sum.elim x (fun _ => 1)) h := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  refine (MvPolynomial.aeval_bind₁ _ _ _).trans ?_
  have e : (fun i : Fin N ⊕ Fin 1 => MvPolynomial.aeval x
      (Sum.elim MvPolynomial.X (fun _ => (1 : MvPolynomial (Fin N) k)) i)) =
      Sum.elim x (fun _ : Fin 1 => (1 : k)) := by
    funext i
    cases i <;> simp
  rw [e]
  exact congrFun (MvPolynomial.aeval_eq_eval _) h

theorem JLin_one_one : LinearSystemMember (fun _ : Fin 1 => (1 : F)) (fun _ => (1 : k)) = 1 := by
  simp [LinearSystemMember]

end Aux

end G
end PadicSections
end
