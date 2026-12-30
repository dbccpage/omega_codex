import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.DiagonalFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem low_eq (hwl : (wl n : GL (Fin n) ℝ) * wl n = 1) (c : ℕ → ℕ × ℂ) (f : GL (Fin n) ℝ → ℂ)
    (hf : Ind (fun i => realQuasiCharacter₂ (c i)) f) (γ : GL (Fin n) ℝ) (hγ : Low (n - 1) γ) :
    f (wl n * γ) = diagonalCharacterProduct₂ c γ * f (wl n) := by
  have hu : ∀ i j : Fin n, j < i → (wl n * γ * wl n : GL (Fin n) ℝ).val i j = 0 := by
    intro i j hij
    rw [conj_apply, hγ _ _ (Or.inl (Fin.rev_lt_rev.2 hij)), if_neg]
    intro h; exact (ne_of_gt hij) (Fin.rev_injective h)
  have hdet : (wl n * γ * wl n : GL (Fin n) ℝ).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (wl n * γ * wl n).isUnit).ne_zero
  rw [det_of_isUpperTriangular (fun i j h => hu i j h)] at hdet
  have hd : ∀ i, γ.val (Fin.rev i) (Fin.rev i) ≠ 0 := fun i => by
    rw [← conj_apply]; exact Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ _)
  let t : Fin n → ℝˣ := fun i => Units.mk0 _ (hd i)
  have hy : Uni ((wl n * γ * wl n) * (dg t)⁻¹) := by
    intro a b hba
    show ((wl n * γ * wl n : GL (Fin n) ℝ).val * diagonal fun i => ((t i)⁻¹ : ℝˣ).val) a b = _
    rw [mul_diagonal]
    rcases hba.lt_or_eq with h | h
    · rw [hu a b h, zero_mul, if_neg (ne_of_gt h)]
    · subst h
      rw [if_pos rfl, conj_apply, Units.val_inv_eq_inv_val]
      exact mul_inv_cancel₀ (hd b)
  have hdec : wl n * γ = ((wl n * γ * wl n) * (dg t)⁻¹) * dg t * wl n := by
    rw [inv_mul_cancel_right, mul_assoc, hwl, mul_one]
  rw [hdec, hf _ _ _ hy]
  congr 1
  refine (Finset.prod_congr rfl fun i _ => ?_)
  rw [om1, dif_pos (hd i)]
  rfl
end

end GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
