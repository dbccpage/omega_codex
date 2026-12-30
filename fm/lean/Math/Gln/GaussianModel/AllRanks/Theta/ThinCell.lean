import Gln.GaussianModel.AllRanks.Theta.ApproximateTheta
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Theta
variable {Ω Ω' L : Lin}

noncomputable def ratioRel (K E : Ω.Sub Unit) (f f' : Ω.Map Unit Unit) : Ω.Sub (Unit ⊕ Unit) := E.prod E ⊓ (f.copair (-f')).preimage K

section
variable {K E : Ω.Sub Unit} {f f' : Ω.Map Unit Unit}

@[simp] theorem rel_ratioRel {x y} : (ratioRel K E f f').Rel x y ↔ (x ∈ E ∧ y ∈ E) ∧ f x - f' y ∈ K := by
  simp [ratioRel, Lin.Sub.Rel, sub_eq_add_neg]

theorem ratioRel_eq : ratioRel K E f f' =
    (f'.graph ⊓ E.comap .fst).relSymm.relComp ((link K (f.image E) (f'.image E)).relComp (f.graph ⊓ E.comap .fst)) := rel_ext fun x y => by
  simp only [rel_ratioRel, rel_relComp, rel_inf, Lin.Map.rel_graph, rel_comap_fst, rel_link, rel_relSymm, Lin.Map.mem_image]
  exact ⟨fun ⟨⟨a, b⟩, k⟩ => ⟨_, ⟨_, ⟨rfl, a⟩, ⟨⟨x, a, rfl⟩, y, b, rfl⟩, k⟩, rfl, b⟩, by rintro ⟨_, ⟨_, ⟨rfl, a⟩, -, k⟩, rfl, b⟩; exact ⟨⟨a, b⟩, k⟩⟩

theorem ratioRel_mem {Q : Class Ω} (k : Q K) (e : Q E) (a : Q f.graph) (b : Q f'.graph) : Q (ratioRel K E f f') :=
  ratioRel_eq ▸ Q.relComp (Q.relSymm (by in_class)) (Q.relComp (link_mem k (Q.relImage a e) (Q.relImage b e)) (by in_class))

theorem map_ratioRel (j : Hom Ω Ω') : j (ratioRel K E f f') = ratioRel (j K) (j E) (j.onMap f) (j.onMap f') := by simp [ratioRel_eq, link]

theorem Theta.graphIso_restrict [Ranked Ω] (r : rk (f.image E) = rk E) : GraphIso (f.graph ⊓ E.comap .fst) ⊥ E ⊥ (f.image E) where
  source := by ext; rw [mem_map_fst]; simp
  target := by ext; rw [mem_map_snd]; simp [and_comm]
  kernel := by rw [← show E ⊓ f.ker = ⊥ from rk_eq_zero.1 (by linarith [f.rk_exact E])]; ext; rw [mem_comap_inl]; simp [and_comm]
  slack := by ext; rw [mem_comap_inr]; simp [eq_comm]

variable [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {T : Frame Ω G P} {A D D' : Divisor G P}

theorem graphIso_ratioRel (d : Disjoint D A) (d' : Disjoint D' A) (w : D.mass + A.mass = T.width) (w' : D'.mass + A.mass = T.width)
    (r : rk E = T.unit * A.mass) (e : f.image E = T.K D) (e' : f'.image E = T.K D') : GraphIso (ratioRel (T.K A) E f f') ⊥ E ⊥ E :=
  ratioRel_eq ▸ graphIso_comp (graphIso_restrict (by simp [e', r, T.rk_K, ← w'])).symm
    (graphIso_comp (by rw [e, e']; exact graphIso_link_K d d' w w') (graphIso_restrict (by simp [e, r, T.rk_K, ← w])))

end

namespace General
variable [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  (H : General v L) {ι : Type} [Finite ι] {ψ ψ' : Profile G} {ε : ℝ}

omit [IsRich Ω] in
theorem exists_incl : ∃ j : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), v.const (j X) ∧ H.emb (j X) = X := by
  refine ⟨H.emb.symm.after (.id L) fun _ _ X => ?_, fun X => ?_⟩ <;> obtain ⟨Y, c, rfl⟩ := H.surjective X
  · simpa using ⟨Y, c, rfl⟩
  · simp [c]

noncomputable def incl : SitedFieldEmbedding L Ω := H.exists_incl.choose

omit [IsRich Ω] in
theorem const_incl (X : L.Sub ι) : v.const (H.incl X) := (H.exists_incl.choose_spec X).1

omit [IsRich Ω] in
@[simp] theorem emb_incl (X : L.Sub ι) : H.emb (H.incl X) = X := (H.exists_incl.choose_spec X).2

omit [IsRich Ω] in
theorem incl_emb {X : Ω.Sub ι} (c : v.const X) : H.incl (H.emb X) = X := (H.emb.eq_iff (H.const_incl _) c).1 (H.emb_incl _)

theorem exists_thin (rich : (Integers.constants L).Rich) (e : ψ.mass = ψ'.mass) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames,
    ψ.mass + α.mass = T.width → ∀ (E : L.Sub Unit) (f f' : L.Map Unit Unit), Neutral E → rk E = T.unit * α.mass →
    H.incl (f.image E) = T.K (ψ.about v.base) → H.incl (f'.image E) = T.K (ψ'.about v.base) →
    ∃ F : Auto Ω, v.field F.1.graph ∧ HasDiv v v.base (⇑ψ - ⇑ψ') F.1.graph ε ε ∧ ∀ y K (a : Auto L) s, H.incl K = T.K (α.about y) →
      Disjoint (ψ.about v.base) (α.about y) → Disjoint (ψ'.about v.base) (α.about y) → On ∅ a.1.graph →
      HasSize (ratioRel K E f (f' * a)) (rk E * s) 0 → relDisc (H.emb (v.val y F.1.graph)) (matrixClass a) ≤ s := by
  filter_upwards [hasDiv_link v.rational_base e p, thin_mass_pos] with α h q T m w E f f' n r i i'
  have u : 0 < rk E := r ▸ mul_pos T.unit_pos q
  obtain ⟨S, s, o, o₁, o₂⟩ := Site.exists_large ((eventually_on E).and ((eventually_on f.graph).and (eventually_on f'.graph)))
  obtain ⟨c, cn, j⟩ := rich.exists_cancel (E' := ⊥) (Class.bot _) n (bot_le.lt_of_ne fun e => by simp [← e, rk_bot] at u) s (Class.bot _) o T.countable
  have cg (f : L.Map Unit Unit) : v.const (H.incl.onMap f).graph := H.incl.map_graph (f := f) ▸ H.const_incl _
  obtain ⟨d, de, dn, dd⟩ : ∃ d : Cancel S ⊥ (H.incl E), d.new = c.new ∧ d.In v.const.toClass ∧ ∀ X : L.Sub (Unit ⊕ Unit), H.incl (c.down X) = d.down (H.incl X) := by
    rw [← H.incl.map_bot]
    exact ⟨c.map H.incl, c.map_new _, ⟨((H.incl.toPHom ⊤).graph_onMap (f := c.ψ) trivial) ▸ H.const_incl _, H.const_incl _⟩, c.map_down _⟩
  have ok (D) : On c.newᶜ (T.K D) := On.mono (T.on_K D) j.symm.subset_compl_right
  rw [Hom.map_image] at i i'
  let R (y) := ratioRel (T.K (α.about y)) (H.incl E) (H.incl.onMap f) (H.incl.onMap f')
  have iso {y} (a : Disjoint (ψ.about v.base) (α.about y)) (b : Disjoint (ψ'.about v.base) (α.about y)) : GraphIso (R y) ⊥ (H.incl E) ⊥ (H.incl E) :=
    graphIso_ratioRel a b (by simpa) (by simpa [← e]) (by simpa) i i'
  have g := iso (v.disjoint_about (v.rational_base.div ψ) α).symm (v.disjoint_about (v.rational_base.div ψ') α).symm
  have od : On d.newᶜ (R v.pt) := de ▸ ratioRel_mem (ok _) (H.incl.on (c.off_new o)) (H.incl.map_graph (f := f) ▸ H.incl.on (c.off_new o₁))
    (H.incl.map_graph (f := f') ▸ H.incl.on (c.off_new o₂))
  have ce := H.const_incl E
  have fr : v.field (R v.pt) := ratioRel_mem (v.field_K m α) (v.const_le ce) (v.const_le (cg f)) (v.const_le (cg f'))
  obtain ⟨F, x⟩ := Auto.exists_graph (graphIso_down g d od)
  refine ⟨F, x ▸ (dn.mono (P' := v.field.toClass) v.const_le).down v.field.bot fr, ?_, fun y K a s k d₁ d₂ oa z => ?_⟩
  · have k (f : L.Map Unit Unit) := HasDiv.of_const v.rational_base (v.const.inf (cg f) (v.const.comap (f := .fst) ce))
    have := (k f').relSymm.relComp ((h T m w).relComp (k f))
    rw [← i, ← i', ← ratioRel_eq, ← r] at this
    simpa [x, u.ne'] using this.down d dn od
  have ry : H.incl (ratioRel K E f f') = R y := by rw [map_ratioRel, k]
  have val : v.val y (R v.pt) = R y := by
    have a : v.const.HasMap ((H.incl.onMap f).copair (-H.incl.onMap f')) := .copair (cg f) (.neg (cg f'))
    have b := v.const.prod ce ce
    refine (v.val y).eq_of_le fr (((v.val y).inf_le (v.const_le b) (v.field.relPreimage (v.const_le a) (v.field_K m α))).trans ?_)
      ((rk_graphIso (iso d₁ d₂)).trans (rk_graphIso g).symm).le
    exact inf_le_inf (v.val_const y b).le (v.val_K y m α ▸ (v.fixes y).preimage_le a (v.field_K m α))
  rw [x, d.fixes_down dn v.const.bot ce (v.fixes y) fr od (by simp) (graphIso_le_pow g), val, ← ry, ← dd, emb_incl]
  have oK : On c.newᶜ K := H.incl.on_iff.1 (k ▸ ok _)
  have g : GraphIso (ratioRel K E f f') ⊥ E ⊥ E := by
    obtain ⟨a, b, c, d⟩ := ry ▸ iso d₁ d₂
    constructor <;> rw [← H.incl.eq_iff] <;> simpa only [Hom.map_map, Hom.map_comap, Lax.map_bot]
  obtain ⟨b, eb⟩ := Auto.exists_graph (graphIso_down g c (ratioRel_mem oK (c.off_new o) (c.off_new o₁) (c.off_new o₂)))
  have ind {ι : Type} [Finite ι] (X : L.Sub ι) : Indep a.1.graph X := ⟨∅, oa, by simp⟩
  have key : (a⁻¹ * b).1.graph = c.down (ratioRel K E f (f' * a)) := rel_ext fun x x' => by
    have comm (i) : a.1 (fun _ => c.ψ x' i) = fun _ => c.ψ (a.1 x') i := by
      simpa using congr($((commute_of_indep (g := .comp (.ofMat (.pull fun _ => i)) c.ψ) (ind _)).eq) x')
    have mem (z) : a.1 z ∈ E ↔ z ∈ E := by
      have := Adic.image_of_indep (ind E)
      rw [a.1.surjective_iff.1 (Auto.bijective a).2, top_inf_eq] at this
      conv_lhs => rw [← this]
      simp [(Auto.bijective a).1.eq_iff]
    rw [Auto.graph_mul, Auto.graph_inv, eb]
    simp only [rel_relComp, rel_relSymm, Lin.Map.rel_graph, exists_eq_right']
    refine c.mem_down.trans (.trans (forall_congr' fun i => ?_) c.mem_down.symm)
    rw [show (⊥ : L.Sub Unit).pow (Unit ⊕ Unit) = ⊥ by simp, sup_bot_eq, sup_bot_eq, mem_iff_rel, mem_iff_rel, rel_ratioRel, rel_ratioRel]
    change (_ ∧ (fun _ => c.ψ (a.1 x') i) ∈ E) ∧ _ - f' (fun _ => c.ψ (a.1 x') i) ∈ K ↔ _
    rw [← comm, mem]; rfl
  have z := hasSize_zero.1 z
  have := c.ht_down_le cn Neutral.bot z.1 (ratioRel_mem oK (c.off_new o) (c.off_new o₁) (Class.HasMap.comp (c.off_new o₂) (On.mono oa (by simp))))
  rw [← eb, relDisc_graph, ← add_zero s]
  refine InvertibleMatrixClass.Size.disc_le ?_
  rw [div_eq_inv_mul, ← matrixClass_inv, ← matrixClass_mul_of_indep (Auto.indep_inv (ind _)), InvertibleMatrixClass.size_matrixClass, key]
  exact .of_height_le₂ (c.down_mem_class cn Bdl.bot z.1) (this.trans (by rw [rk_bot, sub_zero]; exact (div_le_iff₀' u).2 z.2))

end General
end Grand
