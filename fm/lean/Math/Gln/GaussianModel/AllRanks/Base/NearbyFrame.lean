import Gln.GaussianModel.AllRanks.Base.SpanningFrames

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent.Limit (Congruent isOpen_congruent exists_list exists_turn)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {I : Type*} {w δ : ℝ}
  {T T' : Frame Ω G P} {B : Ω.Sub Unit} {R : Set Site}

variable [IsRich Ω]

theorem exists_frame_near (full : C.IsFull) (h : Whole v w T') {s : Finset (Profile G)} {u} {X : Profile G → Ω.Sub Unit} {D} (x : ∀ ψ, v.const (X ψ)) (d : v.const D)
    (p : 0 < δ) (c : Congruent s u δ X (fun ψ => T'.K (ψ.about v.base)) D) {S : Set Site} (cS : S.Countable) (cR : R.Countable) (o : ∀ ψ, On S (X ψ))
    (dT : Disjoint S T'.sites) (dR : Disjoint R S) : ∃ T, Whole v w T ∧ Disjoint R T.sites ∧ ∀ ψ ∈ s, dist (T.K (ψ.about v.base)) (X ψ) ≤ 200 * δ := by
  have := v.rich.isRich_lin
  choose X eX using fun ψ => v.const.exists_incl (x ψ)
  choose Y eY using fun ψ => v.const.exists_incl (v.const_K h.mem (v.rational_base.div ψ))
  obtain ⟨D, rfl⟩ := v.const.exists_incl d
  obtain ⟨n, a, a', z, near⟩ : Congruent s u δ X Y D := by 
    simpa only [Maass.Descent.Limit.Congruent, ← eX, ← eY, ← Hom.map_sup, ← Hom.map_inf, Emb.rk_eq, Emb.dist_eq] using c
  have ind (a b) : Indep (X a) (Y b) := On.indep (v.const.incl.on_iff.1 (eX a ▸ o a)) (v.const.incl.on_iff.1 (eY b ▸ T'.on_K _)) dT
  obtain ⟨Θ, θ, near⟩ := exists_turn <| NearIso.symm (NearIso.of_congruent (N := ⊤) (N' := ⊤) (X := fun i : s => X i) (X' := fun i => Y i) (Q := Y u) (Q' := X u) (D := D)
    rich_top (by simp) (fun e => by rw [top_inf_eq] at e; simp [e] at a) (by simpa using n.ne') (by simp) (by simp) (fun _ => ⟨le_top, ind ..⟩)
    (fun _ => ⟨le_top, (ind ..).symm⟩) (by simp) p (by simpa using a.le) (by simpa using a'.le) (by simpa using z.le) fun i => by simpa using (near i).le) (by simp) (by simp)
  replace θ := θ.hom v.const.incl.toHom
  obtain ⟨U, cU, oΘ⟩ := exists_on (v.const.incl Θ)
  have e (Z : Ω.Sub Unit) : turnEmb θ Z = (v.const.incl Θ).relImage Z := by rw [turnEmb_apply, Maass.Descent.Limit.turn_unit]
  let T : Frame Ω G P := ⟨fun E => turnEmb θ (T'.K E), T'.width, T'.unit, T'.sites ∪ U, T'.unit_pos, T'.countable.union cU,
    fun E => e _ ▸ (On _).relImage (On.inr oΘ) (On.inl (T'.on_K E)), by simp [T'.rk_K], by simp [T'.K_sup]⟩
  have top : T.K 0 = ⊤ := by simp [T, h.top]
  have whole : Whole v w T := ⟨⟨full _ h.mem.1 _ (.of_iso (Q := ⊤) (Θ := v.const.incl Θ) rfl (Class.top _)
    (by simpa [top, h.top] using Maass.Descent.Limit.isPacking_iff.1 θ) fun E => by simpa using e _),
      fun ψ => (e _ ▸ v.const.relImage (v.const.incl_mem Θ) (h.mem.2 ψ) : v.const (turnEmb θ _))⟩, h.width, top⟩
  obtain ⟨g, f, d⟩ := exists_perm_disjoint cS T.countable cR dR
  refine ⟨_, whole.move g, d, fun ψ m => ?_⟩
  rw [← On.fixed (o ψ) f, Frame.move_K, Emb.dist_eq]
  simpa only [T, turnEmb_apply, ← eX, ← eY, ← map_turn, Emb.dist_eq] using near ⟨ψ, m⟩

end Grand.Base
