import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.DeterminantSmoothness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealDeterminantSmooth
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U vl uv ex ex_zero ex_deriv rep_of elemDeriv_eq_deriv Rep Rep.chain smooth_smul_add smooth_elemDeriv)

variable {n : ℕ}

def fo (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) (F : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ :=
  L.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) (σ b) b f x +
    if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) F

theorem cap_eq (u : ℂ) (F : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) :
    capelli (MonoidHom.id (GL (Fin n) ℝ)) u F x =
      ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * fo σ u (List.finRange n) F x := rfl

theorem fo_cons_eq_dE_add (σ : Equiv.Perm (Fin n)) (u : ℂ) (b : Fin n) (L : List (Fin n)) (F : GL (Fin n) ℝ → ℂ) :
    fo σ u (b :: L) F = fun x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) (σ b) b (fo σ u L F) x +
      if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * fo σ u L F x else 0 := rfl

theorem smo_fo (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) :
    IsSmoothOnRealGroup (fo σ u L F) := by
  induction L with
  | nil => exact hF
  | cons b L ih =>
    rw [fo_cons_eq_dE_add]
    by_cases h : σ b = b
    · simp only [h, if_true]
      have e : (fun x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) b b (fo σ u L F) x +
          (u + ((n : ℂ) - 1) / 2 - b.val) * fo σ u L F x) =
          (u + ((n : ℂ) - 1) / 2 - b.val) • fo σ u L F + elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) b b (fo σ u L F) := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact smooth_smul_add ih (smooth_elemDeriv ih _ _) _
    · simp only [h, if_false, add_zero]
      exact smooth_elemDeriv ih _ _

end GeneralLinearForms.GodementJacquet.RealDeterminantSmooth
