import Gln.GaussianModel.AllRanks.Line.RationalVectorSpace

noncomputable section
namespace Maass.Curve.Var
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology

variable {Ω k F : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k] [Complete k] [IsRich k] [Tensor F] {G : HaarGroup} {P Q ι : Type} [Finite ι] [MulAction G P] [Points G P]
  [MulAction G Q] [Points G Q] {C : Curve Ω G Q} [C.IsLine] {D : Curve k G P} [D.IsLine] {v : C.Var} {y : Q}

structure Realises (v : C.Var) (σ : PartialFieldEmb v.const k) (y : Q) (b : Origin D) extends v.Hom b.u (.refl G) where
  const_eq {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.const X → emb X = b.e.emb (σ X)
  val {ι : Type} [Finite ι] {Y : Ω.Sub ι} : v.field Y → b.u.val b.u.base (emb Y) = b.e.emb (σ (v.val y Y))
  K {T U} : T ∈ v.frames → U ∈ D.frames → ValueAt σ.toPPoint y b.o T U → ∀ ψ : Profile G, emb (T.K (ψ.about v.pt)) = (b.e.frame U).K (ψ.about b.u.pt)
  exists_pt {p : PPoint v.field k} : p.Extends σ → ∃ z : Line.Pt b.toBig, ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, v.field Y → z.val (emb Y) = p Y

theorem exists_realises (σ : PartialFieldEmb v.const k) (b : Origin D) (r : v.Rational y) (all : ∀ T ∈ v.frames, ∃ U ∈ D.frames, ValueAt σ.toPPoint y b.o T U) :
    Nonempty (v.Realises σ y b) := by
  have up {T U} (u : U ∈ D.frames) (h : ValueAt σ.toPPoint y b.o T U) : ValueAt (b.e.emb.compPartialFieldEmb σ).toPPoint y b.u.base T (b.e.frame U) :=
    ⟨h.mem, (b.e.width_eq u).trans h.width, (b.e.unit_eq u).trans h.unit, (b.e.sites_eq u).trans h.sites, fun ψ => by rw [b.base_eq, b.e.K_about u, h.K]; rfl⟩
  have maps {T U} (u : U ∈ D.frames) (h : ValueAt σ.toPPoint y b.o T U) : (HaarGroup.Level.refl G).Maps (b.e.emb.compPartialFieldEmb σ ·) T y (b.e.frame U) b.u.base :=
    ⟨by simp [(up u h).width], fun ψ => by rw [(up u h).K, HaarGroup.Level.profile_refl]; rfl⟩
  obtain ⟨ρ, c, val, K⟩ := v.exists_hom_of_surjective b.u (.refl G) HaarGroup.Level.surjective_refl (b.e.emb.compPartialFieldEmb σ) (fun _ _ _ _ => b.const _) r b.u.rational_base
    fun w => let ⟨T, m, l, o⟩ := v.wide w; let ⟨_, u, h⟩ := all T ⟨m, o⟩; ⟨T, ⟨m, o⟩, _, b.e.mem u, l, maps u h⟩
  replace K {T U} (m : T ∈ v.frames) (u : U ∈ D.frames) (h : ValueAt σ.toPPoint y b.o T U) (ψ : Profile G) :
    ρ.emb (T.K (ψ.about v.pt)) = (b.e.frame U).K (ψ.about b.u.pt) := by simpa using (K T m _ (b.e.mem u) (maps u h)).2.K ψ
  refine ⟨ρ, c, val, K, fun {p} x => ?_⟩
  let q := p.push b.e.emb
  have x' : q.Extends (b.e.emb.compPartialFieldEmb σ) := ⟨x.le, fun c => congrArg (b.e.emb ·) (x.eq c)⟩
  let cell {T U} (m : T ∈ v.frames) (u : U ∈ D.frames) (h : ValueAt σ.toPPoint y b.o T U) (ψ : Profile G) : Cell b.u :=
    ⟨b.e.frame U, ψ, q (T.K (ψ.about v.pt)), b.mem u, b.const _, (point_K_le x' m ψ).trans (up u h).K_zero.ge, (up u h).sites ▸ q.on (v.field_K m ψ) (T.on_K _),
      by simp [q.rk_eq (v.field_K m ψ), T.rk_K, (up u h).unit, (up u h).width]⟩
  let Z : Cells b.u := by
    refine ⟨{c | ∃ T ∈ v.frames, ValueAt (b.e.emb.compPartialFieldEmb σ).toPPoint y b.u.base T c.frame ∧ c.K = q (T.K (c.profile.about v.pt))},
      fun ⟨T, m, h, e⟩ g => ⟨_, Ground.move_mem m g, h.move g, (congrArg _ e).trans (q.map_perm g (v.field_K m _)).symm⟩,
      .of_forall fun α w => let ⟨T, m, l, o⟩ := v.wide w; let ⟨_, u, h⟩ := all T ⟨m, o⟩; ⟨cell ⟨m, o⟩ u h α, ⟨T, ⟨m, o⟩, up u h, rfl⟩, rfl, l.trans (up u h).width.ge⟩,
      fun {c} ⟨T, m, h, e⟩ ε z => ?_⟩
    obtain ⟨δ, near, z⟩ := ((Metric.tendsto_nhds.1 (tendsto_K_lower T c.profile v.pt) ε z).and self_mem_nhdsWithin).exists
    filter_upwards [c.profile.thin_isBox (P := Q) z]
    rintro _ box d ⟨T', m', h', e'⟩ rfl s
    have s' : Disjoint T.sites T'.sites := h.sites ▸ h'.sites ▸ s
    refine (rankExcess_sup_inf_le_mul c.on (h.sites ▸ q.on (v.field_K m _) (T.on_K _)) (On.compl d.on s) (On.compl (d.frame.on_K 0) s) d.le
      (e' ▸ (C.lineFamily.value_D h h' m.1 m'.1 c.mem.1 d.mem.1 s' _).ge.trans (point_box x' m m' s' (box v.pt))) ((Frame.D_le ..).trans inf_le_right)).trans ?_
    have l := rankExcess_K_zero_le_unit_mul d.le d.profile.mass_nonneg d.rk_eq
    exact mul_le_mul l (by grw [e, q.exc_value_le₂ (v.field_K m _) (v.field_K m _), excess_le_dist₂, near]) (exc_nonneg ..) ((exc_nonneg ..).trans l)
  obtain ⟨z, f, const, h⟩ := Z.exists_point
  refine ⟨.of z f const, fun a => v.eq_of_frames (p := (Line.Pt.of z f const).point.comp ρ.emb.toPPoint fun _ _ _ => ρ.field)
    ⟨x.le, fun n => (congrArg ((Line.Pt.of z f const).val ·) (c n)).trans (Line.Pt.val_emb ..)⟩ x (fun T m ψ => ?_) a⟩
  obtain ⟨U, u, e⟩ := all T m
  change back _ (z (ρ.emb _)) = _
  rw [K m u e]; exact (congrArg (back b.toBig ·) (h (cell m u e ψ) ⟨T, m, up u e, rfl⟩)).trans (back_emb ..)

namespace Realises
variable {σ : PartialFieldEmb v.const k} {b : Origin D} (ρ : v.Realises σ y b) {Y : Ω.Sub ι} {p : PPoint v.field k}

theorem smul_val (z : Line.Pt b.toBig) (g : G) (a : v.field Y) : (g • z).val (ρ.emb Y) = z.val (ρ.emb (v.tr g Y)) := congrArg (z.val ·) (ρ.tr_eq (g := g) trivial a)

theorem val_smul (g : G) (a : v.field Y) : (g • 0 : Vec b).pt.val (ρ.emb Y) = σ (v.val (g • y) Y) := b.e.emb.eq_iff.1 <| by
  rw [← Vec.val_base, ← b.u.val_tr _ _ (b.field _), ρ.tr_eq (g := g) trivial a, ρ.val (v.field_tr _ a), v.val_tr _ _ a]; rfl

theorem exists_vec (x : p.Extends σ) (n : ¬v.IsInfty p) : ∃ z : Vec b, ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, v.field Y → z.pt.val (ρ.emb Y) = p Y :=
  let ⟨z, h⟩ := ρ.exists_pt x
  ⟨.mk z fun i => n fun ι _ Y a => by rw [← h a, ← h (v.const_le (v.const_infty a)), ← ρ.infty_eq a]; exact i ι _ (b.field _), by rwa [Vec.mk_pt]⟩

end Realises

variable [NoncompactSpace G]

theorem exists_line_realises (σ : PartialFieldEmb v.const k) (r : v.Rational y) : ∃ (D : Curve k G G) (_ : D.IsLine) (_ : Fact D.IsFull) (b : Origin D), Nonempty (v.Realises σ y b) :=
  let ⟨D, l, f, h⟩ := v.exists_change σ r; let ⟨b, e⟩ := exists_origin D 1; ⟨D, l, ⟨f⟩, b, exists_realises σ b r (e ▸ h)⟩

variable [Divisible G]

theorem isAt_of_tendsto_of_rich {σ : PartialFieldEmb v.const k} {p : PPoint v.field k} (x : p.Extends σ) {ℬ : Set (Ω.Sub Unit)} (r : v.Rational y) (f : ∀ B ∈ ℬ, v.field B)
    (free : ∀ g : G, (∀ B ∈ ℬ, v.tr g B = B) → g = 1) (h : ∀ B ∈ ℬ, Tendsto (fun g => dist (p (v.tr g B)) (p (v.val (g • y) B))) (Descent.farAt G y) (𝓝 0)) :
    Descent.IsAt v p y := by
  obtain ⟨B, m, nc⟩ : ∃ B ∈ ℬ, ¬v.const B := by
    obtain ⟨g, n⟩ := (Set.ne_univ_iff_exists_notMem _).1 (isCompact_singleton (x := (1 : G))).ne_univ
    by_contra! c; exact n (free g fun B m => v.val_const _ (c B m))
  obtain ⟨D, _, _, b, ⟨ρ⟩⟩ := exists_line_realises σ r
  obtain ⟨g, t⟩ := exists_tendsto_far G b.u.base
  have t' : Tendsto g atTop (Descent.farAt G y) := tendsto_comap_iff.2 <| (tendsto_far_of_injective _ (orbit_injective C y)).comp fun s n =>
    (t.eventually (compl_image_mem_far (orbitHom G b.u.base) n)).mono fun i h => by_contra fun n => h ⟨g i, n, rfl⟩
  have key {B} (m : B ∈ ℬ) {X} (e : ∀ g : G, (g • 0 : Vec b).pt.val X = p (v.tr g B)) : X = ρ.emb B := dist_eq_zero.1 <|
    tendsto_nhds_unique ((b.u.tendsto_dist_val (b.field X) (b.field _)).comp t) <| ((h B m).comp t').congr fun n => by
      simp only [Function.comp_apply, Vec.val_base, b.e.emb.dist_eq, e, ρ.val_smul _ (f B m), x.eq (v.const_val (r.smul _) (f B m))]
  have ne (X : k.Sub Unit) : b.e.emb X ≠ ρ.emb B := fun e => nc ((ρ.const_iff (f B m)).1 (e ▸ b.const X))
  obtain ⟨z, e⟩ := ρ.exists_vec x fun i => ne (p B) (key m fun g => by rw [Line.Pt.val_emb, i.tr g (f B m)])
  have period {B} (m : B ∈ ℬ) (w : Vec b) : (w + z).pt.val (ρ.emb B) = w.pt.val (ρ.emb B) :=
    (w.add_val z _).trans <| congrArg (w.pt.val ·) (key m fun g => by rw [z.val_translation, Vec.smul_pt, ρ.smul_val _ g (f B m), e (v.field_tr g (f B m))])
  obtain ⟨u, rfl⟩ | far := exists_or_forall_not fun u : G => u • 0 = z
  · obtain rfl := free u fun B m => (ρ.emb.eq_iff (v.field_tr u (f B m)) (f B m)).1 <| key m fun g => by
      rw [← e (v.field_tr g (f B m)), ← ρ.smul_val _ _ (f B m), ← ρ.smul_val _ _ (f B m), Vec.smul_pt, Vec.smul_pt, ← mul_smul, IsAdditive.comm C, mul_smul]
    exact fun _ _ Y a => by rw [← e a, ρ.val_smul 1 a, one_smul, x.eq (v.const_val r a)]
  have same (n : ℕ) : (n • z).pt.val (ρ.emb B) = (0 : Vec b).pt.val (ρ.emb B) := by induction n <;> simp [succ_nsmul, period m, *]
  refine (ne ((0 : Vec b).pt.val (ρ.emb B)) (eq_of_le_of_rk_le (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (not_lt.1 fun pos => ?_))) (by simp)).symm).elim
  obtain ⟨N, h⟩ := b.u.card_special (b.field (ρ.emb B)) (b.field (b.e.emb ((0 : Vec b).pt.val (ρ.emb B)))) univ_mem pos
  obtain ⟨i, h⟩ := h (back _) (fun i => (i.1 • z).pt.point) (fun _ => Line.Pt.extends _) fun i j n u _ s => by
    have n : (j - i : ℤ) ≠ 0 := by omega
    obtain ⟨d, -, pow⟩ := Divisible.out (G := G) n
    have s : u • i.1 • z = j.1 • z := Vec.smul_eq s
    refine far (d.symm u) ((Vec.bijective_zsmul n).1 ?_)
    simp only [← Translates.zpow_zero, ← pow, d.apply_symm_apply]
    rw [sub_smul, natCast_zsmul, natCast_zsmul, ← s, Translates.smul_eq u (_ • z), add_sub_cancel_right]
  simp [same] at h

theorem separates {x : Q} {ℬ : Set (Ω.Sub Unit)} (r : v.Rational x) (f : ∀ B ∈ ℬ, v.field B) (h : ∀ g : G, (∀ B ∈ ℬ, v.tr g B = B) → g = 1) :
    Descent.Separates v x ℬ := fun F _ p σ e t ι _ Y y => by
  obtain ⟨F', _, _, _, N, j, m⟩ := v.exists_complete_rich_field σ
  exact (j.eq_iff (m p e y) (m p e (v.const_le (v.const_val r y)))).1 <| isAt_of_tendsto_of_rich (p := j.toPPoint.comp p (m p e))
    (σ := j.comp σ fun _ _ _ c => e.eq c ▸ m p e (v.const_le c)) ⟨e.le, fun c => congrArg (j ·) (e.eq c)⟩ r f h (fun B n => (t B n).congr fun g =>
      (j.dist_eq (m p e (v.field_tr g (f B n))) (m p e (v.const_le (v.const_val (r.smul g) (f B n))))).symm) ι Y y

end Maass.Curve.Var
