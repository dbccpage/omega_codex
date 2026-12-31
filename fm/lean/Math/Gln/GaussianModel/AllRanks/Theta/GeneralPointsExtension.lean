import Gln.GaussianModel.AllRanks.Theta.Translations
import Gln.GaussianModel.AllRanks.Theta.ThinCell
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

@[simps] def Mean.map {P Q : Type*} (M : Mean P) (π : P → Q) : Mean Q :=
  ⟨fun f => M.Le fun y => f (π y), M.filter.map π, M.le_const, M.le_of_const, M.le_mono, M.le_add, M.le_mul, M.le_closed⟩

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {C : Curve L G P} {C' : Curve Ω G P'} {e : C.Ext C'} {v : C'.Var} {ι : Type} [Finite ι]

structure _root_.Maass.Curve.Ext.IsGround (e : C.Ext C') (v : C'.Var) : Prop where
  const_eq : v.const = e.emb.range
  rational (y) : v.Rational (e.pt y)

theorem Theta.tendsto_far (i : P →[G] P') (h : Function.Injective i) : Tendsto i (far G P) (far G P') := fun _ ⟨K, F, c, f, l⟩ =>
  ⟨K, i ⁻¹' F, c, f.preimage h.injOn, fun y m => have ⟨g, a, z, b, e⟩ := l m; ⟨g, a, g⁻¹ • y, by simpa [← e], by simp⟩⟩

namespace General
variable (h : e.IsGround v) (M : Mean P) (l : M.filter ≤ far G P)

include h in
theorem _root_.Maass.Curve.Ext.IsGround.frame_mem {T} (m : T ∈ C.frames) [IsRich Ω] : e.frame T ∈ v.frames :=
  have ⟨y⟩ := Points.nonempty G (P := P)
  (Curve.Ground.mem_frames_iff (h.rational y)).2 ⟨e.mem m, fun ψ => by simp [e.K_about m, h.const_eq]⟩

@[simps toMean] noncomputable def ofExt : General v L where
  toMean := M.map e.pt
  emb := e.emb.invOn.restrict h.const_eq.le
  surjective X := ⟨e.emb X, by simp [h.const_eq]⟩
  le_far := (Theta.tendsto_far e.pt e.injective).mono_left l
  rational := eventually_map.2 (.of_forall h.rational)

theorem ofExt_le {f s} : (ofExt h M l).Le f s ↔ M.Le (fun y => f (e.pt y)) s := .rfl

@[simp] theorem ofExt_emb (X : L.Sub ι) : (ofExt h M l).emb (e.emb X) = X := by simp [ofExt]

@[simp] theorem ofExt_incl (X : L.Sub ι) : (ofExt h M l).incl X = e.emb X := by
  simpa using (ofExt h M l).incl_emb (X := e.emb X) (by simp [h.const_eq])

theorem ofExt_absorbs {g : G} {c} (a : M.Absorbs (g • ·) c) : (ofExt h M l).Absorbs (g • ·) c := fun f s p k => by
  simpa using a (fun _ => p _) k

theorem ofExt_hasShifts [IsRich Ω] [AddCommGroup P] [Translates G P] [C.IsAffine] (base : v.base = e.pt 0) {c : P → ℝ} {s : ℝ} (le : M.Le c s)
    (a : ∀ᶠ y in M.filter, M.Absorbs (· - y) (c y)) : (ofExt h M l).HasShifts := by
  refine ⟨Function.extend e.pt c 0, s, by simpa [e.injective.extend_apply], eventually_map.2 (a.mono fun y a => ?_)⟩
  have mem {T} (m : T ∈ C.frames) := Curve.IsAffine.plus_mem m (-y)
  have maps {T} (m : T ∈ C.frames) (z) : (HaarGroup.Level.refl G).Maps id (e.frame T) (e.pt (z - y)) (e.frame (T.plus (-y))) (e.pt z) :=
    ⟨by simp [e.width_eq m, e.width_eq (mem m)], by simp [e.K_about m, e.K_about (mem m), sub_eq_add_neg]⟩
  obtain ⟨τ, fix, -, k⟩ := v.exists_hom_of_surjective v (.refl G) HaarGroup.Level.surjective_refl ((SitedFieldEmbedding.id Ω).toPartialFieldEmb _) (fun _ _ _ => id)
    (h.rational (y - y)) (h.rational y) fun w => let ⟨T, m, l⟩ := C.unbounded w; ⟨_, h.frame_mem m, _, e.mem (mem m), e.width_eq m ▸ l, maps m y⟩
  obtain ⟨T, m, w⟩ := C.unbounded 1
  obtain ⟨n, k⟩ := k _ (h.frame_mem m) _ (e.mem (mem m)) (maps m y)
  refine ⟨τ, fun ι _ X => ?_⟩
  have val (x : v.field X) (z) : v.val (e.pt z) (τ.emb X) = v.val (e.pt (z - y)) X :=
    τ.val_eq ((SitedFieldEmbedding.id Ω).toPartialFieldEmb _) (fun _ _ _ x => (fix x).symm) (h.frame_mem m) n (by linarith [e.width_eq m]) k (maps m z) x
  refine ⟨fix, fun x => by rw [val x, sub_self, base], fun t δ x => ⟨τ.field x.1, fun Λ p => ?_⟩⟩
  rw [e.injective.extend_apply]
  exact ((a (fun _ => tiltHt_nonneg p _) (x.le Λ p)).trans (by linarith)).mono (.of_forall fun z => by simp only [tilt, val x.1, le_rfl])

end General
end Grand
