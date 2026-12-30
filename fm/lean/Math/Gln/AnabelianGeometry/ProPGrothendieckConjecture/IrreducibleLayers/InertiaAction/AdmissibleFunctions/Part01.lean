import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module
theorem k2_of : K1 → K2 := by
  intro k1 p _ Γ _ _ _ ζ ι _ _ ρ ⟨z1, z0, zm, zs⟩ ⟨U, c, o, m⟩
  let q := (Fintype.equivFin ι).symm
  have g : IsOpenSubgroupRepresentation fun e => (ρ e).submatrix q q := ⟨U, (continuous_id.matrix_submatrix q q).comp_continuousOn c, by simp [o], fun a i b j => by simp [m a i b j]⟩
  have co : ∀ i k, (fun e => algebraMap ℚ_[p] ℂ_[p] (ρ e i k)) ∈ MatrixCoefficientGerms p Γ := fun i k => Submodule.subset_span ⟨_, _, q.symm i, q.symm k, g, by simp⟩
  refine ⟨co, Matrix.ext fun i k => ?_, ?_⟩
  · have := z0 (∑ j, (fun e => algebraMap ℚ_[p] ℂ_[p] (ρ e i j)) * (fun e => algebraMap ℚ_[p] ℂ_[p] (ρ e⁻¹ j k)) - (1 : Matrix ι ι ℂ_[p]) i k • 1) (mem_of_superset U.mem_nhds_one fun e h => by
      have := congrArg (fun A => algebraMap ℚ_[p] ℂ_[p] (A i k)) (m e h _ (inv_mem h))
      simp only [mul_inv_cancel, o, mul_apply, map_sum, map_mul, one_apply, apply_ite, map_one, map_zero] at this
      simp [← this, one_apply, ite_apply])
    rw [map_sub, map_sum, map_smul, z1, smul_eq_mul, mul_one, sub_eq_zero] at this
    rw [← this, mul_apply]
    exact Finset.sum_congr rfl fun j _ => (zm _ (co i j) _ ((k1 p Γ).1.2 _ (co j k)).1).symm
  refine ((LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] q).isSemisimple_iff _ _ (LinearMap.ext fun x => funext fun i => ?_)).2 (zs _ _ g)
  exact (q.sum_comp fun j => mz ζ ρ (q i) j * x j).symm
end ProPGrothendieck.IR.J2
