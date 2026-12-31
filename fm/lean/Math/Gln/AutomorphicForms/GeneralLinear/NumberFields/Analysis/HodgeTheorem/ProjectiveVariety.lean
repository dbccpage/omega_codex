import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ReadingTangentSpaces
import Gln.GaussianModel.Arakelov.Hodge.ChernForms.ProjectorForms

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement ComplexConjugate Filter Topology
open Arakelov.Hodge.Ext (ι pair)
open scoped ContDiff ComplexOrder

noncomputable section
namespace GeneralLinearForms.KahlerHodge.End
open ConeTangentSpaces
variable {P : Factor} {X : Type} [TopologicalSpace X] (R : UnitaryFrameReading P X)

theorem scale_basic {S : Blocks} (z : ℂ) {a : Form S} (h : a ∈ basic S) : Form.scale z a ∈ basic S := by
  have : (⨆ t : ℕ × ℕ, (basic S).toSubmodule ⊓ type S t.1 t.2) ≤ (basic S).toSubmodule.comap (Form.scale z).toLinearMap :=
    iSup_le fun t a k => by
      change Form.scale z a ∈ basic S
      rw [mem_type.1 k.2]; exact (basic S).smul_mem k.1 _
  exact this (basic_le h)

theorem ev_scale (z : ℂ) (a x) : R.ev (Form.scale z a) x = Ext.scale z (R.ev a x) := by
  induction a with | res α => rw [Form.scale_res, R.ev_res, R.ev_res]; exact map_amb_scale_comm ..

theorem scale_iff {a} (h : a ∈ basic P.blocks) (z c : ℂ) : Form.scale z a = c • a ↔ ∀ x, Ext.scale z (R.ev a x) = c • R.ev a x :=
  ⟨fun e x => by rw [← ev_scale, e, map_smul]; rfl, fun e => R.inj (scale_basic z h) ((basic _).smul_mem h c) (funext fun x => by rw [ev_scale, e, map_smul]; rfl)⟩

theorem exists_hom (M : Kahler P.d X) (e : M.Ω = (basic P.blocks).map R.ev) : ∃ g : M.Ω →ₐ[ℂ] Form P.blocks, (∀ a, g a ∈ basic _ ∧ R.ev (g a) = a.1) ∧ ∀ b ∈ basic _, ∃ a, g a = b := by
  let f : basic P.blocks →ₐ[ℂ] M.Ω := (R.ev.comp (basic _).val).codRestrict _ fun b => e.ge ⟨b, b.2, rfl⟩
  let q := AlgEquiv.ofBijective f ⟨fun a b h => Subtype.ext (R.inj a.2 b.2 congr($h.1)), fun a => let ⟨b, m, s⟩ := e.le a.2; ⟨⟨b, m⟩, Subtype.ext s⟩⟩
  exact ⟨(basic _).val.comp q.symm, fun a => ⟨(q.symm a).2, congr($(q.apply_symm_apply a).1)⟩, fun b m => ⟨q ⟨b, m⟩, congr($(q.symm_apply_apply ⟨b, m⟩).1)⟩⟩

end End
open End

theorem s_end : St_end := fun H hodge patch reading kahler P => by
  obtain ⟨X, _, _, ⟨R⟩⟩ := reading P (H _).1 (patch P)
  obtain ⟨M, e, D⟩ := kahler P X R (H _).1 (patch P)
  have := R.emb.t2Space
  borelize X
  have h := hodge _ X M (H _).1 (H _).2
  obtain ⟨g, ge, onto⟩ := exists_hom R M e
  have inj {a} (z : g a = 0) : a = 0 := Subtype.ext ((ge a).2.symm.trans (by rw [z, map_zero]; rfl))
  have gD {a α} (b : Basic α) (s : res α = g a) : res (d α) = g (M.D a) :=
    R.inj (D α b).1 (ge _).1 (((D α b).2 a (by rw [s, (ge a).2])).symm.trans (ge _).2.symm)
  have cl {a} : g a ∈ closed _ ↔ M.D a = 0 :=
    ⟨fun ⟨_, b, s⟩ => inj ((gD b.1 s).symm.trans b.2), fun z => let ⟨α, b, s⟩ := (ge a).1; ⟨α, ⟨b, by rw [gD b s, z, map_zero]⟩, s⟩⟩
  have ex {a} : a ∈ LinearMap.range M.D → g a ∈ Arakelov.Hodge.exact _ := fun ⟨c, s⟩ => let ⟨α, b, t⟩ := (ge c).1; ⟨α, b, s ▸ gD b t⟩
  have ty {a p q} (t : M.IsType p q a) : g a ∈ type _ p q := mem_type.2 fun z => (scale_iff R (ge a).1 ..).2 (by rw [(ge a).2]; exact t z)
  have deg {a r} (t : g a ∈ ofDegree _ r) : M.IsDeg r a := by have := (scale_iff R (ge a).1 ..).1 (mem_ofDegree.1 t); rwa [(ge a).2] at this
  have le {a} : a ∈ closed P.blocks → a ∈ basic _ := fun ⟨α, b, s⟩ => ⟨α, b.1, s⟩
  have k : g M.k = (Real.pi : ℂ) • fubini (S := P.blocks) () := R.inj (ge _).1 ((basic _).smul_mem (le (pure_fubini _).1) _) (funext fun x => by
    rw [(ge _).2, M.k_eq, map_smul, Pi.smul_apply, R.ev_fubini, smul_inv_smul₀ (by simp)])
  refine ⟨fun r a c t => ?_, fun r a c t n => ?_⟩ <;> obtain ⟨a, rfl⟩ := onto a (le c)
  · obtain ⟨u, m, v, s, rfl⟩ := Submodule.mem_sup.1 (h.span r a (cl.1 c) (deg t))
    rw [map_add]
    refine Submodule.add_mem_sup (ex m) ((Submodule.mem_comap (f := g.toLinearMap)).1 (Submodule.span_le.2 ?_ s))
    exact fun b ⟨z, p, q, s, t⟩ => Submodule.mem_comap.2 (Submodule.subset_span ⟨cl.2 z, p, q, s, ty t⟩)
  · obtain ⟨p, q, b, f, b1, b2, f1, f2, f3, s⟩ := h.dual r a (cl.1 c) (deg t) (mt ex n)
    refine ⟨p, q, g b, (Real.pi : ℂ) ^ P.d • g f, cl.2 b1, ty b2, (closed _).smul_mem (cl.2 f1) _, Submodule.smul_mem _ _ (ty f2), smul_ne_zero (by simp) (mt inj f3), ?_⟩
    have := ex s
    rwa [map_sub, map_mul, map_mul, map_pow, k, smul_pow, mul_smul_comm, ← smul_mul_assoc] at this

end GeneralLinearForms.KahlerHodge
