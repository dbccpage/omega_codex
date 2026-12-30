import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootCoordinates.Linearity

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRootCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem act_one (x : RadicalRoot d n → R) : act 1 x = x := by
  funext α
  by_cases hα : α.1.1 = α.1.2
  · simp only [act, if_pos hα, Units.val_one, one_mulVec]; exact sh_diag x α hα
  · simp only [act, if_neg hα, Units.val_one, Matrix.one_mul, transpose_one, Matrix.mul_one]
    exact sk_off x α hα

theorem act_mul (h h' : GL (Fin n) R) (x : RadicalRoot d n → R) : act (h * h') x = act h (act h' x) := by
  funext α
  simp only [act, sh_act, sk_act, Units.val_mul, mulVec_mulVec, transpose_mul, Matrix.mul_assoc]

theorem act_diagonal_apply (t : Fin n → Rˣ) (x : RadicalRoot d n → R) (α : RadicalRoot d n) :
    act (dg t) x α = (if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * x α := by
  have hv : (dg t : GL (Fin n) R).val = diagonal fun i => (t i : R) := rfl
  by_cases hα : α.1.1 = α.1.2
  · simp only [act, if_pos hα]; rw [hv, mulVec_diagonal, sh_diag x α hα]
  · simp only [act, if_neg hα]
    rw [hv, diagonal_transpose, mul_diagonal, diagonal_mul, sk_off x α hα, Units.val_mul]; ring

theorem shortPart_bracket₂ (x y : RadicalRoot d n → R) : sh (br x y) = 0 := by
  funext i; unfold sh; split_ifs <;> simp [br]

theorem bracket_eq_zero_of_shortPart_eq_zero (x y : RadicalRoot d n → R) (hx : sh x = 0) : br x y = 0 ∧ br y x = 0 :=
  ⟨by funext α; simp [br, hx], by funext α; simp [br, hx]⟩

theorem rootCoordinates_action_torus_bracket (x : RadicalRoot d n → R) : act 1 x = x ∧ (∀ h h' : GL (Fin n) R, act (h * h') x = act h (act h' x)) ∧
    (∀ h : GL (Fin n) R, sh (act h x) = h.val *ᵥ sh x) ∧
    (∀ (t : Fin n → Rˣ) α, act (dg t) x α = (if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * x α) ∧
    ∀ y, sh (br x y) = 0 ∧ sh (x + y) = sh x + sh y ∧ (sh x = 0 → br x y = 0 ∧ br y x = 0) :=
  ⟨act_one x, fun h h' => act_mul h h' x, fun h => sh_act h x, fun t α => act_diagonal_apply t x α,
    fun y => ⟨shortPart_bracket₂ x y, sh_add x y, bracket_eq_zero_of_shortPart_eq_zero x y⟩⟩

end GeneralLinearForms.Proofs₂.SpinorRootCoordinates
