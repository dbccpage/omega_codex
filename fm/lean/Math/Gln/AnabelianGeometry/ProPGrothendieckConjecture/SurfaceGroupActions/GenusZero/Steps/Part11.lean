import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.TraceIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X)
theorem loop_some_eq_conj (c) : M.x (some c) = (M.z (.inr c))⁻¹ * M.z (.inl c) * M.z (.inr c) := by
  have := (M.gen.1 c).2.2 (.ofAdd 1)
  rw [(M.gen.1 c).2.1, (M.gen.1 c).1] at this
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]; exact this
theorem loop_none_eq_prod_inv : M.x none = (List.ofFn fun c => M.z (.inl c)).prod⁻¹ := by
  have := congrArg M.f M.gen.2.1
  simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, (M.gen.1 _).1, map_one] at this
  rw [MarkedLineFrame.x, M.gen.2.2]
  exact eq_inv_of_mul_eq_one_left this
theorem loop_map_generators_eq_map_loop {R : Type} [Ring R] (Φ : X.Q →* R) (c) : lp (fun i => Φ (M.z i)) c = Φ (M.x c) := by
  cases c
  · rw [loop_none_eq_prod_inv, ← ring_inverse_map_eq_map_inv, map_list_prod, List.map_ofFn]; rfl
  · rw [loop_some_eq_conj, map_mul, map_mul, ← ring_inverse_map_eq_map_inv]; rfl
theorem KZ_of_AN_RP_K0_OP_KB_KX : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → K0 → FamilyOperatorExists → OperatorCommutesWithWords → KX → OperatorDifferentialVanishes := by
  intro an rp _ _ kb kx p _ X σ n _ _ _ _ ρ f M ν T nt cm o fi w w'
  obtain ⟨Ψ, r, τ, a, b, c⟩ := trace_snd_eq_neg_of_chi_equivariant an rp kb kx f M.cen nt cm o fi w w'
  have e : (∑ d, (lp (fun i => Ψ (M.z i)) d 0 2 * Ring.inverse (lp (fun i => r (M.z i)) d)).trace).snd = 0 := by
    simp only [loop_map_generators_eq_map_loop, ring_inverse_map_eq_map_inv, TrivSqZeroExt.snd_sum, fun d => c (M.u d) (.ofAdd 1) (M.con.1 d).1 fun e => (M.lop e d).1]
    rw [Finset.sum_neg_distrib, neg_eq_zero, ← toAdd_prod, Fintype.prod_option, show M.u none _ = _ from loop_none_eq_prod_inv M]
    simp [show ∀ c, M.u (some c) _ = _ from loop_some_eq_conj M, map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp, b, (a _).2] at e
  exact e
end ProPGrothendieck.SurfaceGroupOuterActions.K
