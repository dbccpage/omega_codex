import Gln.GaussianModel.AllRanks.Line.PointAtInfinity
import Gln.GaussianModel.AllRanks.Theta.ThinCell
import Gln.GaussianModel.AllRanks.Twisted.Lang.Restriction

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Mirror Filter Topology Theta
noncomputable section
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ψ ψ' α : Profile G} {t t' u δ ε : ℝ} {φ χ φ' χ' : Ω.Map Unit Unit} {x : Unit → Ω.M} {E X Y : Ω.Sub Unit}

theorem apply_mem (i : Indep φ.graph X) (h : x ∈ X) : φ x ∈ X := mem_pow.1 (apply_mem_pow i (mem_pow.2 fun _ => h)) ()

theorem hasDiv_link_wide [C.IsAdditive] (e : ψ.mass = ψ'.mass) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, T.width - ψ.mass - α.mass ∈ Set.Icc 0 ε →
    HasDiv v v.base (⇑ψ - ⇑ψ') (link (T.K (α.about v.pt)) (T.K (ψ.about v.base)) (T.K (ψ'.about v.base)))
      (T.unit * α.mass * (3 * ε)) (T.unit * α.mass * (3 * ε)) := by
  have r₀ := v.rational_base
  set E := ψ.about v.base
  set E' := ψ'.about v.base
  have e₁ : E.mass = ψ.mass := by simp [E]
  have e₂ : E'.mass = ψ.mass := by simp [E', e]
  filter_upwards [C.excess_move_zeros_le (.of_finite (Set.toFinite {E, E'})) (2 * ψ.mass + 2 + ε) p, tendsto_mass_thin.eventually_le_const p,
    tendsto_mass_thin.eventually_le_const one_pos] with α h le one T m ⟨lo, hi⟩
  obtain ⟨U, n, u, j⟩ := v.exists_frame (ψ.mass + 1) T.countable
  have o (A) : On U.sitesᶜ (T.K A) := On.mono (T.on_K A) j.symm.subset_compl_right
  have c (φ : Profile G) : v.dom U (T.K (φ.about v.base)) := ⟨v.const_le (r₀ T m φ), o _⟩
  have k : v.dom U (T.K (α.about v.pt)) := ⟨v.field_K m α, o _⟩
  have z := α.mass_nonneg
  have g : rk (link (T.K (α.about v.pt)) (T.K E) (T.K E')) ≤ T.unit * (2 * (T.width - ψ.mass) - α.mass) := by
    refine (rk_map_fst_add (congruenceRel _ _ _)).ge.trans ?_
    grw [relation_inr_eq, map_fst_congruence, inf_le_left, ← T.K_add (v.disjoint_about (r₀.div ψ') α).symm, T.rk_K_of_le (by linarith), T.rk_K_of_le (by simp; linarith)]
    simp [e₁, ← e]; linarith
  have := hasDiv_of_sections (s := T.unit * α.mass * (3 * ε)) r₀ e n (link_mem k (c ψ) (c ψ')) (by simp [u])
  simp only [u, add_sub_cancel_left, div_one, one_mul, pow_unit] at this
  refine this ?_
  let X := T.K E ⊓ U.K E'
  let Y := T.K E' ⊓ U.K E
  have r {A B : Divisor G P} (a : A.mass = ψ.mass) (b : B.mass = ψ.mass) : rk (T.K A ⊓ U.K B) = T.unit * (T.width - ψ.mass) * U.unit := by
    rw [(Frames.indep_K j.symm _ _).rk_inf, T.rk_K_of_le (by linarith), U.rk_K]; simp [a, b, u]
  replace h := h T m.1 U n.1 j.symm (by linarith) E' (by simp) E (by simp) E (by simp) E' (by simp) (add_comm ..).le α.mass (by simp) (by linarith) (by linarith)
  have d := Curve.excess_diagonal_le₂ m.1 n.1 j.symm α (E := E) (E' := E') (by linarith) (by linarith)
  calc _ ≤ rk (congruenceRel (T.D U α) X Y) := by
        rw [← rk_map_snd_add (congruenceRel _ _ _), relation_inl_eq, show (congruenceRel (T.D U α) X Y).map .snd = Y ⊓ (X ⊔ T.D U α) by
          rw [← map_fst_congruence]; ext; simp only [mem_map_fst, mem_map_snd, rel_congruence_iff]; exact exists_congr fun _ => and_congr and_comm (by rw [← neg_mem_iff, neg_sub])]
        rw [excess_eq_rank_sub_rank_inf₂] at h d
        rw [e₁, e₂, u, Curve.IsAdditive.bound_eq, r e₁ e₂] at d
        rw [r e₂ e₁] at h
        have : α.mass * (T.width - ψ.mass) ≤ 2 * ε * α.mass := by nlinarith
        linarith [mul_le_mul_of_nonneg_left this (mul_pos T.unit_pos U.unit_pos).le, mul_le_mul_of_nonneg_left g U.unit_pos.le]
    _ ≤ _ := rk_mono fun a i => by
      rw [link, v.Γ_inf n ((v.dom U).prod (c ψ) (c ψ')) ((v.dom U).comap k), v.Γ_prod n (c ψ) (c ψ'), v.Γ_comap n k, v.Γ_K n m j,
        v.Γ_const n (r₀ T m ψ) (o _), v.Γ_const n (r₀ T m ψ') (o _)]
      simp only [congruenceRel, X, Y, mem_inf, Lin.Sub.mem_prod, pow_unit] at i ⊢
      have h₁ := U.K_le _ i.1.1.2; have h₂ := U.K_le _ i.1.2.2
      exact ⟨⟨⟨⟨i.1.1.1, h₁⟩, i.1.2.1, h₂⟩, i.2, mem_pow.2 (Sum.rec (fun _ => h₁) fun _ => h₂)⟩, i.1.1.2, i.1.2.2⟩

variable (v) in
structure Graded where
  T : Frame Ω G P
  polys : ℝ → Ω.Sub Unit
  sites : Set Site
  mem : T ∈ v.frames
  whole : T.K 0 = ⊤
  mono : Monotone polys
  sub {t : ℝ} : t ≤ T.width → ∃ U ∈ v.frames, U.width = t ∧ U.unit = T.unit ∧ U.sites = T.sites ∧ ∀ E, U.K E = T.K E ⊓ polys t
  countable : sites.Countable
  disjoint : Disjoint T.sites sites

namespace Graded
variable (g : Graded v)

def fibre : Class Ω := v.const.toClass ⊓ On g.sites

abbrev cell (α : Profile G) : Ω.Sub Unit := g.T.K (α.about v.pt)

structure IsPoly (t : ℝ) (φ : Ω.Map Unit Unit) : Prop where
  nonneg : 0 ≤ t
  const : v.const φ.graph
  on : On (g.T.sites ∪ g.sites) φ.graph
  maps (ψ : Profile G) {u : ℝ} : u + t ≤ g.T.width → g.T.K (ψ.about v.base) ⊓ g.polys u ≤ φ.preimage (g.T.K (ψ.about v.base) ⊓ g.polys (u + t))

theorem polys_mem (l : t ≤ g.T.width) : v.const (g.polys t) ∧ On g.T.sites (g.polys t) := by
  obtain ⟨U, m, -, -, s, e⟩ := g.sub l
  simpa only [e, s, g.whole, top_inf_eq] using And.intro (Curve.Ground.const_K_zero m) (U.on_K 0)

theorem rk_inf (l : t ≤ g.T.width) (E) : rk (g.T.K E ⊓ g.polys t) = g.T.unit * max (t - E.mass) 0 := by
  obtain ⟨U, -, w, u, -, e⟩ := g.sub l
  rw [← e, U.rk_K, w, u]

theorem rk_polys (z : 0 ≤ t) (l : t ≤ g.T.width) (h : g.fibre E) : rk (g.polys t ⊓ E) = g.T.unit * t * rk E := by
  rw [(On.indep (g.polys_mem l).2 h.2 g.disjoint).rk_inf]
  simpa [g.whole, z] using congr($(g.rk_inf l 0) * rk E)

theorem isCompl (l : α.mass ≤ g.T.width) : IsCompl (g.polys α.mass) (g.cell α) := by
  have z : g.polys α.mass ⊓ g.cell α = ⊥ := by simpa [inf_comm] using g.rk_inf l (α.about v.pt)
  refine .of_eq z (eq_of_le_of_rk_le le_top ?_)
  have a := rk_sup_add_inf (g.polys α.mass) (g.cell α)
  have b := g.rk_inf l 0
  rw [← g.whole]
  simp [z, g.whole, g.T.rk_K (α.about _), l] at a b
  simp [g.T.rk_K, α.mass_nonneg.trans l]; linarith

theorem exists_rem (l : α.mass ≤ g.T.width) : ∃ R : Ω.Map Unit Unit, On g.T.sites R.graph ∧ ∀ x, R x ∈ g.polys α.mass ∧ x - R x ∈ g.cell α :=
  ⟨projAlong (g.isCompl l), hasMap_projAlong _ (g.polys_mem l).2 (g.T.on_K _), by simp⟩

variable {g}

namespace IsPoly
variable (h : g.IsPoly t φ)

theorem of_fibre (h : g.fibre φ.graph) : g.IsPoly 0 φ := ⟨le_rfl, h.1, On.inr h.2, fun _ u l _ m => Lin.Map.mem_preimage.2 <|
  apply_mem (On.indep h.2 (Class.inf _ (g.T.on_K _) (g.polys_mem l).2) g.disjoint.symm) (by rwa [add_zero])⟩

include h

theorem mem_polys (m : x ∈ g.polys u) (l : u + t ≤ g.T.width) : φ x ∈ g.polys (u + t) := (Lin.Map.mem_preimage.1 (h.maps 0 l ⟨by simp [g.whole], m⟩)).2

theorem mem_cell (m : x ∈ g.polys u) (l : u + t ≤ g.T.width) (k : x ∈ g.cell α) : φ x ∈ g.cell α := by
  have f := v.field_K g.mem α
  have c : v.const (φ.graph ⊓ (g.polys u).comap .fst) := Class.inf _ h.const (Class.comap _ (g.polys_mem (by linarith [h.nonneg])).1)
  have a := v.field.prod f (v.field.top (ι := Unit))
  have b := v.field.prod (v.field.top (ι := Unit)) f
  refine (rel_prod.1 (rel_le_iff.1 (excess_eq_zero₂.1 (tendsto_nhds_unique_of_frequently_eq (v.tendsto_excess_value (Class.inf _ (v.const_le c) a) b) tendsto_const_nhds
    ((Points.unbounded v.base).mono ?_))) x (φ x) (by simp [m, k]))).2
  rintro _ ⟨ξ, rfl⟩
  refine excess_eq_zero₂.2 (((v.val _).inf_le (v.const_le c) a).trans (rel_le_iff.2 fun x y r => ?_))
  rw [v.val_const _ c, (v.val _).map_prod f (Class.top _)] at r
  rw [(v.val _).map_prod (Class.top _) f]
  simp only [v.val_K _ g.mem, rel_inf, rel_prod, Lin.Map.rel_graph, rel_comap_fst, v.val_const _ (Class.top _), ← Divisor.about_about] at r ⊢
  exact ⟨trivial, r.1.1 ▸ (Lin.Map.mem_preimage.1 (h.maps _ l ⟨r.2.1, r.1.2⟩)).1⟩

theorem mono (l : t ≤ t') : g.IsPoly t' φ :=
  ⟨h.nonneg.trans l, h.const, h.on, fun ψ u k => (h.maps ψ (by linarith)).trans (φ.preimage_mono (inf_le_inf_left _ (g.mono (by linarith))))⟩

protected theorem mul (k : g.IsPoly t' χ) : g.IsPoly (t' + t) (φ * χ) := ⟨add_nonneg k.nonneg h.nonneg, Class.HasMap.comp h.const k.const,
  Class.HasMap.comp h.on k.on, fun ψ u l => by
    grw [k.maps ψ (by linarith [h.nonneg]), h.maps ψ (by linarith), Lin.Map.mul_eq_comp, Lin.Map.preimage_comp, add_assoc]⟩

theorem _root_.Grand.Twisted.Graded.ht_preimage_le [C.IsAdditive] {ι : Type} [Finite ι] {f : Ω.Map ι Unit} {X : Ω.Sub ι} (l : α.mass + t ≤ g.T.width)
    (c : v.const f.graph) (x : v.const X) (y : g.fibre Y) (le : ∀ x ∈ X, f x ∈ g.polys (α.mass + t) ⊓ Y) :
    v.Subbundle₃ (f.preimage (g.cell α) ⊓ X) ∧ v.ht (f.preimage (g.cell α) ⊓ X) ≤ g.T.unit * α.mass * rk Y * t := by
  obtain ⟨U, m, w, u, s, e⟩ := g.sub l
  have k {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : v.const X) := v.const_iff.1 h
  have a := Class.inf v.Subbundle₃ (v.subbundle_kernel m α) (Class.pow (κ := Unit) _ (k y.1).1)
  have b := Class.comap (f := Mat.snd (ι := ι)) _ a
  obtain ⟨d, z⟩ := k (Class.inf _ c (Class.comap (f := .fst) _ x))
  rw [show f.preimage (g.cell α) ⊓ X = ((U.K (α.about v.pt) ⊓ Y.pow _).comap .snd ⊓ (f.graph ⊓ X.comap .fst)).map .fst by
    ext x; rw [mem_map_fst]; have := le x; simp [e] at this ⊢; grind]
  have i := v.ht_inf_pow (v.subbundle_kernel m α) y.1 (On.indep (U.on_K _) y.2 (s ▸ g.disjoint))
  rw [v.ht_K m, w, u, add_sub_cancel_left, max_eq_left h.nonneg] at i
  exact ⟨Class.map _ (Class.inf _ b d), by
    linarith [v.ht_exact (Class.inf _ b d) .fst, v.ht_nonneg (Class.inf _ (Class.inf _ b d) (Class.comap (f := .fst) _ (Class.bot _))), v.ht_sup_inf b d,
      v.ht_nonneg (Class.sup _ b d), v.ht_comap_le a (Mat.snd (ι := ι))]⟩

end IsPoly

variable (g) in
structure Jets (α : Profile G) (E : Ω.Sub Unit) where
  c : Cancel (g.T.sites ∪ g.sites) ⊥ (g.polys α.mass ⊓ E)
  const : c.In v.const.toClass
  fibre : g.fibre E
  le : α.mass ≤ g.T.width

namespace Jets
variable (J : g.Jets α E)

def Acts (φ φ' : Ω.Map Unit Unit) : Prop := ∀ a x, φ (coord J.c a x) - coord J.c a (φ' x) ∈ g.cell α

include J in
theorem rk_eq : rk (g.polys α.mass ⊓ E) = g.T.unit * α.mass * rk E := g.rk_polys α.mass_nonneg J.le J.fibre

theorem on_ratioRel (h : g.IsPoly t φ) (k : g.IsPoly t' χ) (y : g.fibre Y) : On J.c.newᶜ (ratioRel (g.cell α) (g.polys α.mass ⊓ Y) φ χ) :=
  J.c.off_new (ratioRel_mem (On.inl (g.T.on_K _)) (Class.inf _ (On.inl (g.polys_mem J.le).2) (On.inr y.2)) h.on k.on)

theorem exists_acts (h : g.IsPoly t φ) (m : ∀ x ∈ E, φ x ∈ E) : ∃ φ', J.Acts φ φ' := by
  obtain ⟨R, o, r⟩ := g.exists_rem J.le
  obtain ⟨φ', e⟩ := exists_gives J.c (φ := R * φ) (J.c.off_new (Class.HasMap.comp (On.inl o) h.on)) fun x k =>
    ⟨(r _).1, apply_mem (φ := R) (On.indep o J.fibre.2 g.disjoint) (m x k.2)⟩
  exact ⟨φ', fun a x => e a x ▸ (r _).2⟩

variable {J} (h : J.Acts φ φ')
include h

theorem Acts.eq_iff (k : J.Acts χ χ') {x y} : φ' x = χ' y ↔ ∀ a, φ (coord J.c a x) - χ (coord J.c a y) ∈ g.cell α := by
  refine (coord_inj J.c).symm.trans (forall_congr' fun a => ⟨fun e => by simpa [e] using sub_mem (h a x) (k a y), fun e => sub_eq_zero.1 ?_⟩)
  exact (g.isCompl J.le).inf_eq_bot.le (mem_inf.2 ⟨sub_mem (mem_inf.1 (coord_mem J.c a _).1).1 (mem_inf.1 (coord_mem J.c a _).1).1,
    by convert sub_mem e (sub_mem (h a x) (k a y)) using 1; abel⟩)

theorem Acts.unique (k : J.Acts φ χ') : φ' = χ' := Lin.Map.ext fun _ => (h.eq_iff k).2 (by simp)

theorem Acts.down_eq (k : J.Acts χ χ') : J.c.down (ratioRel (g.cell α) (g.polys α.mass ⊓ E) φ χ) = χ'.graph.relSymm.relComp φ'.graph := rel_ext fun x y => by
  simpa [-mem_inf, rel_down, (mem_inf.1 (coord_mem J.c _ _)).1, ← h.eq_iff k] using eq_comm

theorem Acts.graph_eq : φ'.graph = J.c.down (ratioRel (g.cell α) (g.polys α.mass ⊓ E) φ 1) := by
  rw [h.down_eq (χ' := 1) (by simp [Acts])]; exact rel_ext (by simp [eq_comm])

theorem Acts.mul (k : J.Acts χ χ') (p : g.IsPoly t φ) (q : g.IsPoly t' χ) (l : α.mass + t' + t ≤ g.T.width) : J.Acts (φ * χ) (φ' * χ') := fun a x => by
  have m x := (mem_inf.1 (coord_mem J.c a x).1).1
  simpa using add_mem (p.mem_cell (sub_mem (q.mem_polys (m x) (by linarith [p.nonneg])) (g.mono (by simp [q.nonneg]) (m _))) l (k a x)) (h a (χ' x))

variable (p : g.IsPoly t φ)
include p

theorem Acts.rk_ker : rk φ'.ker = rk (φ.preimage (g.cell α) ⊓ (g.polys α.mass ⊓ E)) / rk (g.polys α.mass ⊓ E) := by
  rw [show φ'.ker = J.c.down (φ.preimage (g.cell α)) by ext x; simpa [mem_down_unit] using h.eq_iff (χ := 0) (χ' := 0) (x := x) (y := 0) (by simp [Acts]),
    J.c.rk_down (J.c.off_new (Class.HasMap.preimage p.on (On.inl (g.T.on_K _))))]
  simp

theorem Acts.field : v.field φ'.graph := h.graph_eq ▸ (J.const.mono (P' := v.field.toClass) v.const_le).down (Class.bot _)
  (ratioRel_mem (v.field_K g.mem α) (v.const_le (Class.inf _ (g.polys_mem J.le).1 J.fibre.1)) (v.const_le p.const) (Auto.one_mem _))

theorem Acts.hasDiv [C.IsAdditive] (m : ∀ x ∈ E, φ x ∈ E) (l : α.mass + t ≤ g.T.width) : HasDiv v v.base 0 φ'.graph t 0 := by
  have c := Class.inf _ (g.polys_mem J.le).1 J.fibre.1
  have one := IsPoly.of_fibre (g := g) (φ := 1) (Auto.one_mem _)
  obtain ⟨b, le⟩ := ht_preimage_le p (f := φ.copair (-1)) l (Class.HasMap.copair p.const (.neg one.const)) (Class.prod _ c c) J.fibre fun x k => by
    rw [Lin.Sub.mem_prod] at k
    rw [Lin.Map.copair_apply]
    exact add_mem ⟨p.mem_polys k.1.1 l, m _ k.1.2⟩ (neg_mem (mem_inf.2 ⟨g.mono (by simp [p.nonneg]) k.2.1, k.2.2⟩))
  have z := J.c.pos
  rw [rk_bot, sub_zero] at z
  simpa only [← h.graph_eq, ← J.rk_eq, zero_div, mul_div_cancel_left₀ _ z.ne'] using
    ((hasDiv_zero (R := ratioRel _ _ _ _) v.rational_base).2 ⟨_, b, le, (dist_eq_zero.2 (inf_comm ..)).le⟩).down J.c J.const (J.on_ratioRel p one J.fibre)

theorem Acts.rk_ker_le (i : ∀ x ∈ E, φ x = 0 → x = 0) (l : α.mass + t ≤ g.T.width) (le : α.mass + t ≤ δ * g.T.width) : rk φ'.ker ≤ δ := by
  have z := J.c.pos
  rw [rk_bot, sub_zero] at z
  have a : 0 < α.mass := α.mass_nonneg.lt_of_ne' fun e => by rw [J.rk_eq] at z; simp [e] at z
  have t0 := p.nonneg
  have w : g.T.width - t ≤ g.T.width := by linarith
  obtain ⟨R, o, r⟩ := g.exists_rem J.le
  have s : φ.image (g.polys (g.T.width - t) ⊓ E) ≤ φ.image (g.polys α.mass ⊓ E) ⊔ g.cell α := Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <|
    Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨R x, ⟨(r x).1, apply_mem (On.indep o J.fibre.2 g.disjoint) m.2⟩, rfl⟩, _,
      p.mem_cell (sub_mem (mem_inf.1 m).1 (g.mono (by linarith) (r x).1)) (by simp) (r x).2, by simp⟩
  have j := v.rk_le_jets g.mem (ψ := α) (n := ⌈g.T.width / α.mass⌉₊) (Class.HasMap.image p.const (Class.inf _ (g.polys_mem w).1 J.fibre.1))
    (by simp [g.whole]) ((div_le_iff₀ a).1 (Nat.le_ceil _))
  have n := (Nat.ceil_lt_add_one (div_nonneg (a.le.trans J.le) a.le)).le
  have k : rk (φ.image (g.polys (g.T.width - t) ⊓ E)) = g.T.unit * (g.T.width - t) * rk E := by
    rw [← g.rk_polys (by linarith) w J.fibre, ← φ.rk_exact (_ ⊓ E), right_eq_add, rk_eq_zero]
    exact bot_unique fun x m => i x m.1.2 (Lin.Map.mem_preimage.1 m.2)
  rw [Frame.jets, Frame.mark, bot_inf_eq, sup_bot_eq, pow_unit, ← mul_div_assoc, div_le_div_iff_of_pos_right g.T.unit_pos, k] at j
  grw [n, s, excess_sup_le₂, excess_self₃, add_zero, ← φ.gc.l_u_le (g.T.K _), φ.excess_image_le₄, excess_eq_rank_sub_rank_inf₂, inf_comm (_ ⊓ E), ← div_mul_cancel₀ (rk (_ ⊓ (_ ⊓ E))) z.ne',
    ← h.rk_ker p, J.rk_eq] at j
  · rw [J.rk_eq] at z
    have : g.T.width - t ≤ (g.T.width + α.mass) * (1 - rk φ'.ker) :=
      le_of_mul_le_mul_left (by convert mul_le_mul_of_nonneg_left j a.le using 1 <;> field_simp) z
    nlinarith [rk_nonneg φ'.ker]
  all_goals first | simp | have := a.le.trans J.le; positivity

end Jets
end Graded
end
end Grand.Twisted
