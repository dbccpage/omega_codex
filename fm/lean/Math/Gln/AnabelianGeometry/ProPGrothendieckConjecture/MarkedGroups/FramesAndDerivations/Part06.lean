import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.DerivationCoordinates

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X) {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} {D T : X.Q → Matrix n n (PS p σ)} {b : X.Q → PS p σ}
theorem sum_primitive_marks_eq_sum_trace (d : duD ρ D) (d' : duD ρ T) (c : isCupTracePrimitive ρ D T b) (h : ∀ i, D (M.x i) = 0) (h' : ∀ y, D (M.f y) = 0) :
    ∑ i, b (M.x i) = ∑ i : Fin M.N.n, (ρ 1 * D (M.ζ i.succ) * ρ (M.ζ i.succ)⁻¹ * T (M.f (M.N.x i.succ))⁻¹ * ρ (M.f (M.N.x i.succ))).trace := by
  have a j : D (M.a j) = 0 := (congrArg D (frame_map_generator M _)).symm.trans (h' _)
  have k j : D (M.a (.inl j) * M.a (.inr j) * (M.a (.inl j))⁻¹ * (M.a (.inr j))⁻¹) = 0 :=
    (derivationKernel d).mul_mem ((derivationKernel d).mul_mem ((derivationKernel d).mul_mem (a _) (a _)) ((derivationKernel d).inv_mem (a _))) ((derivationKernel d).inv_mem (a _))
  rw [sum_cupTracePrimitive_eq (framed_surface_relation M) (fun c => frame_map_mark_eq_conj M c.succ) d d' c (fun _ => h _) _ rfl (fun _ _ _ => .inr (h' _)) (fun _ _ _ => .inr (k _)) fun _ _ => .inr (k _)]
  simp only [cupTracePrimitive_commutator_of_right d c _ (a _), a, mul_zero, zero_mul, trace_zero, Finset.sum_const_zero, add_zero]
theorem pairingLinearKillsScalars_holds : PairingLinearKillsScalars := by
  intro p _ X σ n _ _ _ _ ρ f M T dT
  refine ⟨⟨⟨⟨⟨{D | IsFamilyDerivation ρ D ∧ PairToZeroRelLoops M.x ρ D T}, ?_⟩, ⟨(evM X σ n (continuousFunctionSubmodule X)).zero_mem, by simp⟩, 0, by simp, by simp⟩, ?_⟩, fun D => ⟨.rfl, ?_⟩⟩, ?_⟩
  · rintro D E ⟨d, b, u, v⟩ ⟨e, c, w, y⟩
    exact ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).add_mem d.1 e.1, fun s t => by simp only [Pi.add_apply, d.2, e.2]; noncomm_ring⟩, b + c,
      fun s t => by simp only [Pi.add_apply, u s, w s, mul_add, add_mul, trace_add]; ring, by simp [Finset.sum_add_distrib, v, y]⟩
  · rintro r D ⟨d, b, u, v⟩
    exact ⟨⟨(evM X σ n (continuousFunctionSubmodule X)).smul_mem r d.1, fun s t => by simp [d.2]⟩, r • b, fun s t => by simp [u s, mul_add], by simp [← Finset.mul_sum, v]⟩
  · rintro s s0 d ⟨-, b', u, v⟩
    obtain ⟨b, c⟩ := exists_cupTrace_primitive f d dT
    refine ⟨d, b, c, (mul_eq_zero.1 ?_).resolve_left s0⟩
    have := sum_primitive_marks_eq_sum_trace M (D := 0) (b := s • b - b') (by simp [duD]) dT.2 (fun r t => by simp [c r, u r]; ring) (fun _ => rfl) fun _ => rfl
    simpa [v, ← Finset.mul_sum] using this
  · rintro h l ⟨cl, lx⟩ lf D e
    have d : IsFamilyDerivation ρ D := e ▸ ⟨fun i j I => ((show Continuous (zC p) from (continuous_algebraMap _ _).comp continuous_subtype_val).comp (continuous_toAdd.comp cl)).mul (f i j I).1, fun s t => by simp [add_smul]⟩
    obtain ⟨b, c⟩ := exists_cupTrace_primitive f d dT
    refine ⟨d, b, c, (sum_primitive_marks_eq_sum_trace M d.2 dT.2 c (fun i => by simp [e, lx]) fun y => by simp [e, show l (M.f y) = 1 from DFunLike.congr_fun lf y]).trans (Finset.sum_eq_zero fun i _ => ?_)⟩
    have τ s t : (T (s * t) * ρ (s * t)⁻¹).trace = (T s * ρ s⁻¹).trace + (T t * ρ t⁻¹).trace := by
      rw [dT.2, add_mul, trace_add, mul_assoc, mul_assoc, trace_mul_comm (ρ s), mul_assoc]
      simp [← map_mul]
    have := τ (M.f (M.N.x i.succ))⁻¹ (M.ζ i.succ)
    rw [show (M.f (M.N.x i.succ))⁻¹ * M.ζ i.succ = M.ζ i.succ * (M.x i.succ)⁻¹ by rw [frame_map_mark_eq_conj]; group, τ, show T (M.x i.succ)⁻¹ = 0 from (derivationKernel dT.2).inv_mem (h _),
      zero_mul, trace_zero, add_comm, add_left_inj, inv_inv] at this
    simp only [e, map_one, one_mul, smul_mul_assoc, ← map_mul, mul_inv_cancel, trace_smul, ← this, smul_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
