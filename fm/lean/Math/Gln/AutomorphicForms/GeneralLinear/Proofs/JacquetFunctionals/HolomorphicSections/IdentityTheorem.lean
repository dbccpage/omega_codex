import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicSectionIdentityTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : LastRowNormIwasawa := by
  intro 𝕜 _ n y t o hy ho
  have hb : ∀ c : Fin (n + 1), (y * dg t).val (Fin.last n) c = if c = Fin.last n then (t (Fin.last n)).val else 0 := by
    intro c
    have : (y * dg t).val (Fin.last n) c = y.val (Fin.last n) c * (t c).val := by
      rw [Units.val_mul]
      show (y.val * diagonal fun i => (t i).val) (Fin.last n) c = _
      rw [Matrix.mul_diagonal]
    rw [this, hy _ _ (Fin.le_last c)]
    by_cases hc : c = Fin.last n
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  have hrow : ∀ b, (y * dg t * o).val (Fin.last n) b = (t (Fin.last n)).val * o.val (Fin.last n) b := by
    intro b
    rw [Units.val_mul, Matrix.mul_apply]
    simp [hb]
  have ho1 : ∑ k, ‖o.val (Fin.last n) k‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun ho (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ∀ k, o.val (Fin.last n) k * o.val.conjTranspose k (Fin.last n) = ((‖o.val (Fin.last n) k‖ ^ 2 : ℝ) : 𝕜) := by
      intro k
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]
      push_cast; rfl
    simp only [h2] at h1
    have h3 : ((∑ k, ‖o.val (Fin.last n) k‖ ^ 2 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by push_cast; exact_mod_cast h1
    exact RCLike.ofReal_injective h3
  unfold nv
  simp only [hrow, norm_mul, mul_pow]
  rw [← Finset.mul_sum, ho1, mul_one]

end GeneralLinearForms.Proofs₂.HolomorphicSectionIdentityTheorem
