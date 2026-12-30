import Gln.GaussianModel.AllRanks.Line.Specialisation

namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve k G P} [C.IsAdditive] {T : Frame k G P} {e : ℝ}

theorem exists_subInf (m : T ∈ C.frames) (p : 0 ≤ e) : ∃ U ∈ C.full.frames, U.width = T.width - e ∧ U.unit = T.unit ∧ U.sites = T.sites ∧
    (∀ E, U.K E = T.K E ⊓ C.KernelAtInfinity T e) ∧ U.K 0 = C.KernelAtInfinity T e := by
  obtain ⟨b, -⟩ := exists_origin C (Points.nonempty G).some
  obtain ⟨x, -, h⟩ := exists_infinite_pt b.toBig
  obtain ⟨ψ, a⟩ := exists_profile_mass G p
  refine ⟨⟨fun E => T.K E ⊓ C.KernelAtInfinity T e, T.width - e, T.unit, T.sites, T.unit_pos, T.countable, fun E => (On _).inf (T.on_K E) (on_kernelAtInfty m e),
    fun E => by rw [rk_K_inf_kernelAtInfty m E p, sub_right_comm], fun _ _ => by rw [T.K_sup, inf_inf_distrib_right]⟩, ?_, rfl, rfl, rfl, fun _ => rfl, inf_of_le_right (kernelAtInfty_le m e)⟩
  exact Frame.HasValue.mem_full (C := b.C'.restrict b.e.pt b.e.injective) (x := x.point) (T := ((b.e.frame T).sub (ψ.about b.u.pt)).restrict b.e.pt b.e.injective)
    ⟨fun _ => b.field _, by simp [b.e.width_eq m, a], (b.e.unit_eq m).symm, (b.e.sites_eq m).symm,
      fun E => (kernelAtInfty_sub m E e).symm.trans (by rw [← a, ← h _ (C.sub_mem m E), x.K_sub_eq m, add_comm]; rfl)⟩ ⟨_, b.C'.sub_mem (b.e.mem m) _, rfl⟩ fun w =>
    let ⟨T, m, l⟩ := C.unbounded w; ⟨_, ⟨_, b.e.mem m, b.e.restrict_frame m⟩, l, T, m, fun _ => b.field _, rfl, rfl, rfl, fun _ => (x.val_emb _).symm⟩

end Maass.Curve
