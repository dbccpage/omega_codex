import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceDeterminantSign
open GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms

theorem det_eps (k : ℕ) : (blockScalarDiagonal 1 (-1 : ℚˣ) : GL (Fin (k + 1)) ℚ).val.det = -1 := by
  show (diagonal fun a : Fin (k + 1) => if a.val < 1 then ((-1 : ℚˣ) : ℚ) else 1).det = -1
  rw [det_diagonal, Fin.prod_univ_succ]
  simp

theorem main : ClassicalMaassForms.St_q0 → InvariantFunctionNonzeroAtPositiveDet := by
  intro h0 n τ e F hn hF hne
  obtain ⟨hj, -, -, -, -, hr, -⟩ := h0 n τ e
  have inv : ∀ γ g, F (rat γ * g) = F g := fun γ g => hF γ g (fun a b h => absurd a.isLt (by omega))
  obtain ⟨g, hg⟩ : ∃ g, F g ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨g, hg, hd⟩ : ∃ g, F g ≠ 0 ∧ 0 < (gr τ g).val.det := by
    have hu : (gr τ g).val.det ≠ 0 := ((gr τ g).isUnit.map Matrix.detMonoidHom).ne_zero
    rcases lt_or_gt_of_ne hu with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine ⟨rat (blockScalarDiagonal 1 (-1 : ℚˣ)) * g, by rwa [inv], ?_⟩
      rw [map_mul, hr, Units.val_mul, det_mul]
      have : (GeneralLinearGroup.map (algebraMap ℚ ℝ) (blockScalarDiagonal 1 (-1 : ℚˣ) : GL (Fin (k + 1)) ℚ)).val.det = -1 := by
        show ((algebraMap ℚ ℝ).mapMatrix (blockScalarDiagonal 1 (-1 : ℚˣ) : GL (Fin (k + 1)) ℚ).val).det = -1
        rw [← RingHom.map_det, det_eps]; simp
      rw [this]; linarith
    · exact ⟨g, hg, h⟩
  refine ⟨(infinitePlaceEmbedding _ e (gr τ g))⁻¹ * g, gr τ g, ?_, hd, ?_⟩
  · rw [map_mul, map_inv, (hj _).1, inv_mul_cancel]
  · rwa [mul_inv_cancel_left]

end GeneralLinearForms.Proofs₂.LaplaceDeterminantSign
