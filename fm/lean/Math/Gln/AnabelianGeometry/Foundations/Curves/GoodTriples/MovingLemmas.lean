import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem JLin_basis_eq_coe_sum {k F : Type} [Field k] [Field F] [Algebra k F] {G : HDiv k F} {N : ℕ}
    (b : Module.Basis (Fin N) k (LSp G)) (x : Fin N → k) :
    LinearSystemMember (fun i => (b i : F)) x = ((∑ i, x i • b i : LSp G) : F) := by
  simp [LinearSystemMember, Algebra.smul_def]

theorem eval_bind_sumElim_X_C {k : Type} [Field k] {N r : ℕ} (s : Fin N → k) (t : Fin r → k)
    (h : MvPolynomial (Fin N ⊕ Fin r) k) :
    MvPolynomial.eval s (MvPolynomial.bind₁ (Sum.elim MvPolynomial.X
      (fun j => MvPolynomial.C (t j))) h) = MvPolynomial.eval (Sum.elim s t) h := by
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  have e : (fun v => MvPolynomial.eval₂Hom (RingHom.id k) s
      (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (t j)) v)) = Sum.elim s t := by
    funext v; cases v <;> simp
  rw [e]; rfl

theorem eval_bind_sumElim_C_X {k : Type} [Field k] {N r : ℕ} (s : Fin N → k) (t : Fin r → k)
    (h : MvPolynomial (Fin r ⊕ Fin N) k) :
    MvPolynomial.eval s (MvPolynomial.bind₁ (Sum.elim (fun j => MvPolynomial.C (t j))
      MvPolynomial.X) h) = MvPolynomial.eval (Sum.elim t s) h := by
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  have e : (fun v => MvPolynomial.eval₂Hom (RingHom.id k) s
      (Sum.elim (fun j => MvPolynomial.C (t j)) MvPolynomial.X v)) = Sum.elim t s := by
    funext v; cases v <;> simp
  rw [e]; rfl

theorem basis_combination_ne_zero_of_coord_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] {G : HDiv k F} {N : ℕ}
    (b : Module.Basis (Fin N) k (LSp G)) {x : Fin N → k} {j : Fin N} (hj : x j ≠ 0) :
    LinearSystemMember (fun i => (b i : F)) x ≠ 0 := by
  rw [JLin_basis_eq_coe_sum]
  intro h0
  have h1 : (∑ i, x i • b i : LSp G) = 0 := Subtype.ext h0
  have := congrArg (fun v => b.repr v j) h1
  simp [Finsupp.single_apply] at this
  exact hj this

theorem linearCombination_repr_one {k F : Type} [Field k] [Field F] [Algebra k F] {G : HDiv k F} {N : ℕ}
    (b : Module.Basis (Fin N) k (LSp G)) (h1 : (1 : F) ∈ LSp G) :
    LinearSystemMember (fun i => (b i : F)) (fun i => b.repr ⟨1, h1⟩ i) = 1 := by
  rw [JLin_basis_eq_coe_sum]
  have := b.sum_repr ⟨1, h1⟩
  rw [this]

theorem isDivOf_one_zero₆ (k F : Type) [Field k] [Field F] [Algebra k F] :
    IsDivOf k F (1 : F) 0 := fun V t _ => by simp

theorem linearCombination_const_one {k F : Type} [Field k] [Field F] [Algebra k F] :
    LinearSystemMember (k := k) (fun _ : Fin 1 => (1 : F)) (fun _ => 1) = 1 := by
  simp [LinearSystemMember]

theorem mul_div_lt_of_pos_of_lt {p n i : ℕ} (hp : 0 < p) (hi : i < n) : p * i / n < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.mul_lt_mul_of_pos_left hi hp

end G
end PadicSections

end
