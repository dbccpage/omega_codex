import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.GeneralPosition.InducedFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.GeneralPosition.BlockExtension

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
theorem inducedFamilyExtraLine_holds : InducedFamilyExtraLine := by
  intro p _ X M O y o
  have c : ProcyclicUniformWeights.Cyc M.x⁻¹ ≤ M.u.range := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (inv_mem ⟨_, rfl⟩)) (isCompact_range M.con.1).isClosed
  obtain ⟨μ, ⟨m1, m2⟩, -⟩ := (unipotent_rp_holds.2 p X Empty Unit 1 fun k l I => ⟨continuous_const, fun q => ⟨by
    rw [Subsingleton.elim I 0]; exact norm_one.le, (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt zero_lt_one)⟩⟩).2.2.2.2.1 1
  obtain ⟨d, k, si, D, f, s, e, u, t, T, b⟩ := exists_induced_family_general_position O y (markSys_generators_loop_inv M) (fun q _ m => o q _ (let ⟨_, m⟩ := Set.mem_iUnion.1 m; c m)) (μ := fun q => μ q () () 0)
    ⟨m1.1 _ _ _, fun _ h => (h trivial).elim, fun x _ z _ => by simp only [m1.2, MonoidHom.one_apply, mul_one, one_mul]; rfl⟩ (z := M.z (.inr 0))
    (by rw [show μ (M.z (.inr 0)) = 1 from congrFun m2 _]; exact one_ne_zero)
  obtain ⟨E, e, x0, h⟩ := exists_derivation_vanishing_same_trace f e (u 0).choose_spec
  rw [← h] at t
  by_contra z
  have A : _ = _ := not_not.1 fun w => z ⟨d, k, si, E, f, s, e, x0, w⟩
  obtain ⟨ρ, D, r, r0, f, s, e, x0, h⟩ := exists_block_triangular_extension_family M f s e x0 b
  obtain ⟨ρ', D', f, s, e, g⟩ := exists_family_preserving_traces finSumFinEquiv f s e
  refine z ⟨d, k + 1, ρ', D', f, s, e, (g _).1 x0, fun w => ?_⟩
  have B := ((congrArg _ (g y).2.1).symm.trans w).trans (congrArg₂ _ (g y).2.2.1 (g y).2.2.2)
  have tf : ∀ (a : Matrix (Fin (k + 3)) (Fin (k + 3)) (PS p (Fin d))) b c (e : Matrix (Fin 1) (Fin 1) _), (fromBlocks a b c e).trace = a.trace + e.trace := fun _ _ _ _ => Fintype.sum_sum_type _
  rw [(h y).1, (h y⁻¹).1, (h y).2] at B
  simp only [fromBlocks_multiply, tf, Matrix.mul_zero, Matrix.zero_mul, add_zero, trace_zero, Matrix.smul_mul, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin] at B
  have C : (E y * si y⁻¹).trace = (E y).trace := mul_left_cancel₀ r0 (by push_cast at A B; linear_combination r * A - B)
  exact T (mul_right_cancel₀ t (C ▸ A)).symm
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
