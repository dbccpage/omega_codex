import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Decay.ProductDecay

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaSizeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_component_idele_pos_and_inv (v : Pl k) (u : (Ad k)ˣ) : 0 < ‖pv v u.val‖ ∧ ‖pv v (u⁻¹).val‖ = ‖pv v u.val‖⁻¹ := by
  have h : pv v u.val * pv v (u⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have h0 : pv v u.val ≠ 0 := left_ne_zero_of_mul_eq_one h
  refine ⟨norm_pos_iff.2 h0, ?_⟩
  rw [← norm_inv]; congr 1; exact eq_inv_of_mul_eq_one_right h

theorem um (B : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((B.nrm v x).2.2 y).2

theorem integralAdele_mul₂ {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (hx v) (norm_nonneg _) (hy v)
theorem integralAdele_one_entry (i j : Fin n) : IsIntegralAdele₂ ((1 : Matrix (Fin n) (Fin n) (Ad k)) i j) := fun v => by
  by_cases e : i = j
  · subst e; simp
  · simp [one_apply_ne e]
theorem component_one_entry (v : Pl k) (i j : Fin n) : pv v ((1 : Matrix (Fin n) (Fin n) (Ad k)) i j) = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) i j := by
  by_cases e : i = j
  · subst e; simp
  · simp [one_apply_ne e]

theorem zero_le_decayFunction (P : ℕ) (M : (Ad k)ˣ) (x : Ad k) : 0 ≤ gz P M x := by
  unfold gz; split_ifs <;> positivity

end GeneralLinearForms.Proofs₂.MatrixZetaSizeBound
