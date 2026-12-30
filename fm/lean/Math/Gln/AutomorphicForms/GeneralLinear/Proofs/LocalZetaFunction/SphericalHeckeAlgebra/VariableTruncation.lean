import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeRelation.TwoVariableRelation

open Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricFunctionAnnihilation
open GeneralLinearForms.GodementJacquet

theorem p1 {i l : ℕ} {P : ℂ[X]} {F : MvPolynomial ℕ ℂ} {Qt : MvPolynomial (ℕ ⊕ ℕ) ℂ}
    (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (A B : ℕ → R), A 0 = 1 → B 0 = 1 →
      MvPolynomial.aeval (fun j => ∑ p ∈ ad i l j, A p.1 * B p.2) F =
        MvPolynomial.aeval (Sum.elim A B) Qt * Polynomial.aeval (A i) P)
    (E : Type) [AddCommGroup E] [Module ℂ E] (A B : ℕ → Module.End ℂ E)
    (hc : ∀ S ∈ Set.range A ∪ Set.range B, ∀ T ∈ Set.range A ∪ Set.range B, S * T = T * S)
    (hA : A 0 = 1) (hB : B 0 = 1) :
    ∃ Ψ : MvPolynomial ℕ ℂ →ₐ[ℂ] Module.End ℂ E, (∀ j, Ψ (MvPolynomial.X j) = ∑ p ∈ ad i l j, A p.1 * B p.2) ∧
      ∃ Q, Ψ F = Q * Polynomial.aeval (A i) P := by
  let _ : CommRing (Algebra.adjoin ℂ (Set.range A ∪ Set.range B)) := Algebra.adjoinCommRingOfComm ℂ (fun a ha b hb _ => hc a ha b hb)
  let A' : ℕ → Algebra.adjoin ℂ (Set.range A ∪ Set.range B) := fun p => ⟨A p, Algebra.subset_adjoin (Or.inl ⟨p, rfl⟩)⟩
  let B' : ℕ → Algebra.adjoin ℂ (Set.range A ∪ Set.range B) := fun p => ⟨B p, Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)⟩
  refine ⟨(Subalgebra.val (Algebra.adjoin ℂ (Set.range A ∪ Set.range B))).comp
    (MvPolynomial.aeval fun j => ∑ p ∈ ad i l j, A' p.1 * B' p.2), fun j => ?_,
    ⟨(MvPolynomial.aeval (Sum.elim A' B') Qt).val, ?_⟩⟩
  · rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact map_sum (Subalgebra.val (Algebra.adjoin ℂ (Set.range A ∪ Set.range B))) _ _
  · rw [AlgHom.comp_apply, h _ A' B' (Subtype.ext hA) (Subtype.ext hB)]
    have := Polynomial.aeval_subalgebra_coe P (Algebra.adjoin ℂ (Set.range A ∪ Set.range B)) (A' i)
    exact congrArg (fun T => (MvPolynomial.aeval (Sum.elim A' B') Qt).val * T) this

def sg (n : ℕ) : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ :=
  MvPolynomial.aeval fun j => if j ≤ n then MvPolynomial.X j else 0

theorem sg_X_eq_X_of_le {n j : ℕ} (h : j ≤ n) : sg n (MvPolynomial.X j) = MvPolynomial.X j := by simp [sg, h]
theorem sg_X_eq_zero_of_not_le {n j : ℕ} (h : ¬ j ≤ n) : sg n (MvPolynomial.X j) = 0 := by simp [sg, h]

theorem le_of_mem_vars_sg (n : ℕ) (F : MvPolynomial ℕ ℂ) : ∀ j ∈ (sg n F).vars, j ≤ n := by
  intro j hj
  have := MvPolynomial.vars_bind₁ (fun j => if j ≤ n then (MvPolynomial.X j : MvPolynomial ℕ ℂ) else 0) F hj
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 this
  by_cases h : a ≤ n
  · simp only [h, if_true, MvPolynomial.vars_X, Finset.mem_singleton] at ha
    exact ha ▸ h
  · simp [h] at ha

theorem eval_sg_eq_eval_of_vanishing (n : ℕ) (g : ℕ → ℂ) (hg : ∀ j, ¬ j ≤ n → g j = 0) (F : MvPolynomial ℕ ℂ) :
    MvPolynomial.eval g (sg n F) = MvPolynomial.eval g F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [sg]
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    by_cases h : j ≤ n
    · rw [sg_X_eq_X_of_le h]
    · rw [sg_X_eq_zero_of_not_le h, map_zero, MvPolynomial.eval_X, hg j h]

end GeneralLinearForms.Proofs₂.SymmetricFunctionAnnihilation
