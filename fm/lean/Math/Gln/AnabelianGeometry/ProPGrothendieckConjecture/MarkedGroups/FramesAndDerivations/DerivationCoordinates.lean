import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.CommonKernelForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.TraceIdentity
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X) {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
theorem frame_map_mark_eq_conj (c) : M.f (M.N.x c) = M.ζ c * M.x c * (M.ζ c)⁻¹ := eq_mul_inv_of_mul_eq (M.gen.2.2.1 c _).symm
theorem frame_map_generator (i) : M.f (M.B.z i) = X.z (M.e (.inl i)) := congrFun M.gen.1 i
theorem framed_surface_relation : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i => M.a (.inl i)) (fun i => M.a (.inr i)) (Fin.cons (M.x 0) fun c => M.f (M.N.x c.succ) : Fin (M.N.n + 1) → X.Q) = 1 := by
  have e : M.x 0 = M.f (M.N.x 0) := by simp [frame_map_mark_eq_conj, M.gen.2.1]
  have := congrArg M.f M.N.ms.2.2.1
  simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def, frame_map_generator, e] using this
theorem exists_derivation_killing_later_loops [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) (u : HandleIndex M.N.g → Matrix n n (PS p σ)) (U : Fin M.N.n → Matrix n n (PS p σ)) :
    ∃ D, IsFamilyDerivation ρ D ∧ (∀ j, D (M.a j) = u j) ∧ ∀ c : Fin M.N.n, D (M.ζ c.succ) = U c ∧ D (M.x c.succ) = 0 := by
  obtain ⟨D, d, v⟩ := (derivation_with_given_values p X σ n ρ f (Sum.elim (Sum.elim u (fun c => (U c * ρ (M.x c.succ) - ρ (M.f (M.N.x c.succ)) * U c) * ρ (M.ζ c.succ)⁻¹) ∘ M.N.e.symm) U ∘ M.e.symm)).exists
  refine ⟨D, d, fun j => by simpa using congrFun v (M.e (.inl (M.N.e (.inl j)))), fun c => ?_⟩
  have z : D (M.ζ c.succ) = U c := by simpa [M.gen.2.1] using congrFun v (M.e (.inr c))
  have y : D (M.f (M.N.x c.succ)) = (U c * ρ (M.x c.succ) - ρ (M.f (M.N.x c.succ)) * U c) * ρ (M.ζ c.succ)⁻¹ :=
    (congrArg D ((congrArg M.f (M.N.gen c)).trans (frame_map_generator M _))).trans (by simpa using congrFun v (M.e (.inl (M.N.e (.inr c)))))
  have e := congrArg D (M.gen.2.2.1 c.succ (.ofAdd 1))
  rw [d.2, d.2, y, z, mul_assoc, ← map_mul, inv_mul_cancel, map_one ρ, mul_one, sub_add_cancel, add_eq_left] at e
  exact ⟨z, by simpa [← mul_assoc, ← map_mul] using congrArg (ρ (M.ζ c.succ)⁻¹ * ·) e⟩
theorem exists_cupTrace_primitive [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) {D T} (d : IsFamilyDerivation ρ D) (d' : IsFamilyDerivation ρ T) : ∃ b, isCupTracePrimitive ρ D T b := by
  obtain ⟨β, -, -, h⟩ := hasCupProductPrimitive_of_isIntegralFamily f d d'
  refine ⟨fun s => (β s * ρ s⁻¹).trace, fun s t => ?_⟩
  beta_reduce
  rw [h, _root_.mul_inv_rev, map_mul, ← mul_assoc, trace_mul_comm, trace_mul_comm (β s)]
  simp only [mul_add, add_mul, trace_add, mul_assoc (β s), ← mul_assoc (ρ s⁻¹), ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one, mul_one, one_mul]
  ring
theorem derivationPairingDuality_holds : DerivationPairingDuality := by
  intro p _ X σ n _ _ _ _ ρ f M T dT h
  have : IsDomain (PS p σ) := NoZeroDivisors.to_isDomain _
  let V := (X.Q → Matrix n n (PS p σ)) × (X.Q → PS p σ)
  let W : Submodule (PS p σ) V :=
    { carrier := {v | IsFamilyDerivation ρ v.1 ∧ (∀ c : Fin M.N.n, v.1 (M.x c.succ) = 0) ∧ isCupTracePrimitive ρ v.1 T v.2}
      zero_mem' := ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).zero_mem, by simp [V]⟩, fun _ => rfl, fun s t => by simp [V]⟩
      add_mem' := fun {v w} a b => ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).add_mem a.1.1 b.1.1, fun s t => by simp only [V, Prod.fst_add, Pi.add_apply, a.1.2, b.1.2]; noncomm_ring⟩,
        fun c => by simp [V, a.2.1, b.2.1], fun s t => by simp only [V, Prod.fst_add, Prod.snd_add, Pi.add_apply, a.2.2 s, b.2.2 s, mul_add, add_mul, trace_add]; ring⟩
      smul_mem' := fun r v a => ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).smul_mem r a.1.1, fun s t => by simp [V, a.1.2]⟩, fun c => by simp [V, a.2.1], fun s t => by simp [V, a.2.2 s, mul_add]⟩ }
  let ψ (i : n × n) : V →ₗ[PS p σ] PS p σ := ⟨⟨fun v => (ρ (M.x 0)⁻¹ * v.1 (M.x 0)) i.1 i.2, fun v w => by simp [V, mul_add]⟩, fun r v => by simp [V]⟩
  let φ : V →ₗ[PS p σ] PS p σ := ⟨⟨fun v => ∑ c, v.2 (M.x c), fun v w => by simp [V, Finset.sum_add_distrib]⟩, fun r v => by simp [V, Finset.mul_sum]⟩
  obtain ⟨s, s0, z, q⟩ := exists_mul_eq_sum_of_vanish_common_kernel ψ φ Finset.univ W fun v m a => by
    have e : ρ (M.x 0)⁻¹ * v.1 (M.x 0) = 0 := Matrix.ext fun i j => a (i, j) (Finset.mem_univ _)
    obtain ⟨b, c, e⟩ := h v.1 m.1 (Fin.cases (by simpa [← mul_assoc, ← map_mul] using congrArg (ρ (M.x 0) * ·) e) m.2.1)
    have d0 : duD ρ 0 := by simp [duD]
    have c0 : isCupTracePrimitive ρ 0 T (v.2 - b) := fun s t => by simp [c, m.2.2 s]; ring
    have := sum_cupTracePrimitive_eq (framed_surface_relation M) (fun c => frame_map_mark_eq_conj M c.succ) d0 dT.2 c0 (fun _ => rfl) _ rfl (fun _ _ _ => .inr rfl) (fun _ _ _ => .inr rfl) fun _ _ => .inr rfl
    simp only [cupTracePrimitive_commutator_of_right d0 c0 _ rfl] at this
    exact show ∑ c, v.2 (M.x c) = 0 by simpa [e] using this
  let Z : Matrix n n (PS p σ) := of fun i j => -z (j, i)
  let T' : X.Q → Matrix n n (PS p σ) := fun q => s • T q - (Z * ρ q - ρ q * Z)
  have d' : duD ρ T' := fun a b => by simp only [T', dT.2, map_mul, smul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
  obtain ⟨k1, k2⟩ := vanish_on_generators_of_pairToZero_key (framed_surface_relation M) (fun c => frame_map_mark_eq_conj M c.succ) d' fun u v U => by
    obtain ⟨D, d, a, y⟩ := exists_derivation_killing_later_loops M f (Sum.elim u v) U
    obtain ⟨b, c⟩ := exists_cupTrace_primitive f d dT
    refine ⟨D, d.2, fun i => ⟨a _, a _⟩, y, fun t => s * b t + (ρ t⁻¹ * D t * Z).trace, fun r t => ?_, ?_⟩
    · have e : (ρ t⁻¹ * (ρ r⁻¹ * D r * ρ t * Z)).trace = (ρ r⁻¹ * D r * ρ t * Z * ρ t⁻¹).trace := trace_mul_comm ..
      have e' (Y) : ρ r⁻¹ * (ρ r * Y) = Y := by simp [← mul_assoc, ← map_mul]
      have e'' : ρ t * ρ t⁻¹ = 1 := by simp [← map_mul]
      simp only [T', c r, d.2, _root_.mul_inv_rev, map_mul, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, mul_assoc, e', e'', mul_one] at e ⊢
      linear_combination e
    · have e : s * ∑ c, b (M.x c) = ∑ i, z i * (ρ (M.x 0)⁻¹ * D (M.x 0)) i.1 i.2 := q (D, b) ⟨d, fun c => (y c).2, c⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, e, Fin.sum_univ_succ]
      generalize ρ (M.x 0)⁻¹ * D (M.x 0) = Y
      simp [(y _).2, Z, trace, mul_apply, Fintype.sum_prod_type, mul_comm]
  have m : ⇑ρ ∈ evM X σ n (continuousFunctionSubmodule X) := fun k l I => (f k l I).1
  have m' : T' ∈ evM X σ n (continuousFunctionSubmodule X) := by
    have := sub_mem ((evM X σ n (continuousFunctionSubmodule X)).smul_mem s dT.1) (sub_mem (ev_m_mul m Z 1) (ev_m_mul m 1 Z))
    simp only [mul_one, one_mul] at this
    exact this
  refine ⟨s, Z, s0, fun t => sub_eq_zero.1 (mem_closed_subgroup_of_generators M.B.pro M.B.fr ((derivationKernel d').comap M.f) (IsClosed.preimage M.con.2.1 (ProPGrothendieck.SurfaceGroupOuterActions.A.r1_cl m' fun _ _ _ => continuous_const)) (fun i => ?_) t)⟩
  obtain ⟨(i | i) | i, rfl⟩ := M.N.e.surjective i
  exacts [(congrArg T' (frame_map_generator M _)).trans (k2 i).1, (congrArg T' (frame_map_generator M _)).trans (k2 i).2, (congrArg (T' ∘ M.f) (M.N.gen i)).symm.trans (k1 i)]
theorem derivationPairingDuality_of_pairingLinearKillsScalars (_ol : PairingLinearKillsScalars) : DerivationPairingDuality := derivationPairingDuality_holds
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
