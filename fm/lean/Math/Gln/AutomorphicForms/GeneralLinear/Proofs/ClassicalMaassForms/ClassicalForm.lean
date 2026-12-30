import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassClassicalForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n : ℕ}

theorem refl (i : Fin n) : ∃ o : GL (Fin n) ℝ, o.val * o.valᵀ = (1 : ℝ) • 1 ∧ o.val.det = -1 := by
  let d : Fin n → ℝ := Function.update (fun _ => 1) i (-1)
  have hd : ∀ j, d j * d j = 1 := fun j => by
    by_cases h : j = i
    · subst h; simp [d]
    · simp [d, Function.update_of_ne h]
  have hm : (diagonal d) * (diagonal d) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j; exact hd j
  refine ⟨⟨diagonal d, diagonal d, hm, hm⟩, ?_, ?_⟩
  · show diagonal d * (diagonal d)ᵀ = _
    rw [diagonal_transpose, hm, one_smul]
  · show (diagonal d).det = -1
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp

theorem main : ClassicalMaassForms.ClassicalCuspFunctionProperties := by
  intro n N φ h
  refine ⟨fun σ hσ g => h.inv σ (fun a b => hσ a (Set.mem_univ a) b) g, h.cusp, fun o ho _ g => h.hn g o 1 (by rw [ho, one_smul]),
    fun g o t _ ho => h.hn g o (t * t) ?_, ?_⟩
  · rw [ho, transpose_smul, transpose_one, smul_mul_smul_comm, mul_one]
  · obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h.ne (funext hc)
    have hdx : x.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
    rcases lt_or_gt_of_ne hdx with hneg | hpos
    · have hn : Nonempty (Fin n) := by
        by_contra hc
        rw [not_nonempty_iff] at hc
        rw [det_isEmpty] at hneg
        linarith
      obtain ⟨i⟩ := hn
      obtain ⟨o, ho, hdo⟩ := refl i
      refine ⟨x * o, ?_, by rw [h.hn x o 1 ho]; exact hx⟩
      rw [Units.val_mul, det_mul, hdo]; linarith
    · exact ⟨x, hpos, hx⟩

end GeneralLinearForms.Proofs₂.MaassClassicalForm
