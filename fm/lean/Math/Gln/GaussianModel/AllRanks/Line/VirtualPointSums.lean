import Gln.GaussianModel.AllRanks.Line.RankTransfer

noncomputable section
namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology MeasureTheory

variable {k F F' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor F] [Tensor F'] {G : HaarGroup} {P ι : Type} [Finite ι] [MulAction G P] [Points G P]
  {C : Curve k G P} {T : Frame k G P} {e e' : G ≃ₜ* G} {x y : P} {Y : k.Sub ι}

variable (C e) in
structure HasDilates : Prop where
  preserving : MeasurePreserving e
  out (x y : P) : ∀ T ∈ C.full.frames, ∃ U ∈ C.full.frames, KernelsCorrespond e x y T U

theorem HasDilates.of_pow [C.IsLine] {n : ℤ} (p : MeasurePreserving e) (h : ∀ g, e g = g ^ n) : C.HasDilates e := ⟨p, fun x y _ m =>
  let ⟨U, ⟨V, u, c⟩, d, _⟩ := IsLine.exists_dilate p h m x y; ⟨U, C.isFull_full V u U c, d⟩⟩

theorem HasDilates.trans (h : C.HasDilates e) (h' : C.HasDilates e') : C.HasDilates (e.trans e') := ⟨h'.1.comp h.1, fun x y T m =>
  let ⟨V, v, a⟩ := h'.out x x T m; let ⟨U, u, b⟩ := h.out x y V v
  ⟨U, u, b.1.trans a.1, fun ψ => by rw [b.K, a.K]; congr 2; ext; simp⟩⟩

theorem HasDilates.symm [C.IsAdditive] (h : C.HasDilates e) : C.HasDilates e.symm :=
  have p : MeasurePreserving e.symm := h.1.symm e.toHomeomorph.toMeasurableEquiv
  ⟨p, fun x y T m => by
    obtain ⟨V, v, a⟩ := h.out x x T m
    obtain ⟨U, ⟨V, u, c⟩, d, -⟩ := KernelsCorrespond.exists_frame (o := x) ⟨a.1.symm, fun ψ => by rw [a.K]; congr 2; ext; simp⟩ p ⟨V, v, .refl V⟩ ⟨T, m, .refl T⟩ m a.1.ge x y
    exact ⟨U, C.isFull_full V u U c, d⟩⟩

namespace Var
variable (v : C.Var)

theorem full_spec : ((Ext.ofFull C).var v).const = v.const ∧ ((Ext.ofFull C).var v).field ≤ v.field ∧
    (∀ z {ι : Type} [Finite ι] {Y : k.Sub ι}, v.field Y → ((Ext.ofFull C).var v).val z Y = v.val z Y) ∧ ∀ {z}, v.Rational z → ((Ext.ofFull C).var v).Rational z := by
  let u := (Ext.ofFull C).var v
  let i := (Ext.ofFull C).varHom v
  have c : u.const = v.const := le_antisymm (fun _ _ _ ⟨_, h, e⟩ => e ▸ h) fun _ _ X h => ⟨X, h, rfl⟩
  have mem {T} (m : T ∈ v.frames) : T ∈ u.frames := (Ext.ofFull C).frame_mem m
  exact ⟨c, (i.field_eq rfl Function.injective_id).trans_le (sup_le (c.trans_le v.const_le) fun _ _ _ ⟨_, h, e⟩ => e ▸ h),
    fun z _ _ _ => v.eq_val (p := (u.val z).restrict fun _ _ _ => i.field) ⟨v.const_le, fun h => u.val_const z (c.ge h)⟩ fun _ m => u.val_K z (mem m),
    fun r => let ⟨T, m, l, o⟩ := v.wide 1; Ground.rational_of_frame (mem ⟨m, o⟩) (one_pos.trans_le l) (c ▸ r T ⟨m, o⟩)⟩

theorem val_K_full (r : v.Rational x) (m : T ∈ C.full.frames) (o : T.Over v.const x) (ψ : Profile G) :
    v.field (T.K (ψ.about v.pt)) ∧ ∀ y, v.val y (T.K (ψ.about v.pt)) = T.K (ψ.about y) := by
  obtain ⟨c, f, val, rat⟩ := v.full_spec
  have n := (Ground.mem_frames_iff (rat r)).2 ⟨m, c.symm ▸ o⟩
  have a := f (field_K _ n ψ)
  exact ⟨a, fun y => (val y a).symm.trans (val_K _ y n ψ)⟩

theorem exists_endo [C.IsAdditive] (h : C.HasDilates e) (r : v.Rational x) (r' : v.Rational y) : ∃ τ : PartialFieldEmb v.field k, τ.toPPoint.Fixes v.const ∧
    ∀ {ι : Type} [Finite ι] {Y : k.Sub ι}, v.field Y →
      v.field (τ Y) ∧ v.h0 (τ Y) = v.h0 Y ∧ v.infty (τ Y) = v.infty Y ∧ ∀ g : G, v.val (g • y) (τ Y) = v.val (e g • x) Y := by
  obtain ⟨c, f, val, rat⟩ := v.full_spec
  let u := (Ext.ofFull C).var v
  let i := (Ext.ofFull C).varHom v
  have s := HaarGroup.Level.scale_ofEquiv e 1 one_pos h.1
  obtain ⟨ρ, fix, at', -⟩ := u.exists_hom_of_surjective u (.ofEquiv e 1 one_pos) (HaarGroup.Level.surjective_ofEquiv e 1 one_pos) ((SitedFieldEmbedding.id k).toPartialFieldEmb _) (fun _ _ _ => id) (rat r) (rat r')
    fun w => let ⟨T, m, l, o⟩ := u.wide w; let ⟨U, n, d⟩ := h.out x y T m
      ⟨T, ⟨m, o⟩, U, n, l, by rw [s, one_mul, d.width], fun ψ => by rw [d.K]; exact congrArg (fun ψ : Profile G => T.K (ψ.about x)) (by ext; simp)⟩
  refine ⟨ρ.emb.restrict fun _ _ _ => i.field, ⟨v.const_le, fun h => fix (c.ge h)⟩, fun {_ _ Y} a => ?_⟩
  have a' : u.field Y := i.field a
  have b := f (ρ.field a')
  refine ⟨b, funext fun w => ?_, ?_, fun g => ?_⟩
  · have h0 {ι : Type} [Finite ι] {Y : k.Sub ι} (a : v.field Y) : u.h0 Y w = v.h0 Y w := by simpa using! i.h0_eq a w
    simpa [s, h0 a, h0 b] using! ρ.h0_eq a' w
  · exact (i.infty_eq b).symm.trans ((ρ.infty_eq a').trans ((fix (u.const_infty a')).trans (i.infty_eq a)))
  · change v.val _ (ρ.emb Y) = _
    rw [← val _ b, ← u.val_tr _ _ (ρ.field a'), ρ.tr_eq trivial a', at' (u.field_tr _ a'), ← val _ a]; exact u.val_tr _ _ a'

variable {v} {σ : PartialFieldEmb v.const F} {p q r p' r' : PPoint v.field F}

theorem IsSum.symm [C.IsAdditive] (h : v.IsSum p q r) : v.IsSum q p r := fun ι _ X Y Z c x y z b => by
  rw [sup_comm (q X)]; exact h ι Y X Z c y x z fun g g' => by rw [sup_comm (v.val (g • v.base) Y), IsAdditive.comm C g g']; exact b g' g

theorem IsSum.comp {N : SubField F'} {a b c : PPoint v.field F'} (h : v.IsSum a b c) (s : PPoint N F)
    (e : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → (N (a Y) ∧ p Y = s (a Y)) ∧ (N (b Y) ∧ q Y = s (b Y)) ∧ N (c Y) ∧ r Y = s (c Y)) : v.IsSum p q r :=
  fun ι _ X Y Z n x y z l => by
    obtain ⟨a, f⟩ := (e ι X x).1; obtain ⟨b, f'⟩ := (e ι Y y).2.1; obtain ⟨c, f''⟩ := (e ι Z z).2.2
    grw [f, f', f'', s.sup_le a b, s.rk_sup_le (N.sup a b) c]; exact h ι X Y Z n x y z l

theorem IsSum.isSum_of_ultralimit {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] (Φ : Point (FieldUltraproduct 𝒰 K) F) {a b c : ∀ i, PPoint v.field (K i)}
    (h : ∀ᶠ i in 𝒰, v.IsSum (a i) (b i) (c i))
    (e : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → p Y = Φ (ulim 𝒰 (a · Y)) ∧ q Y = Φ (ulim 𝒰 (b · Y)) ∧ r Y = Φ (ulim 𝒰 (c · Y))) : v.IsSum p q r :=
  fun ι _ X Y Z n x y z l => by
    have := HasLim.pPoint a fun _ => x; have := HasLim.pPoint b fun _ => y; have := HasLim.pPoint c fun _ => z
    grw [(e ι X x).1, (e ι Y y).2.1, (e ι Z z).2.2, Φ.sup_le, Φ.rk_sup_le, ← ultralimit_sup, ← ultralimit_sup]
    exact rk_ultralimit_le (h.mono fun _ h => h ι X Y Z n x y z l)

theorem IsSum.extends (h : v.IsSum p q r) (x : q.Extends σ) : p.Extends σ ∧ r.Extends σ := by
  have key {ι : Type} [Finite ι] {X : k.Sub ι} (c : v.const X) (s : PPoint v.field F) (l : s X ≤ p X ⊔ q X ⊔ r X) : s X = σ X := by
    have f := v.const_le c
    have b := h ι X X X (rk X) f f f (by simp [v.val_const _ c])
    rw [s.eq_of_le f l b, ← q.eq_of_le f (le_sup_of_le_left le_sup_right) b, x.eq c]
  exact ⟨⟨v.const_le, fun c => key c p (le_sup_of_le_left le_sup_left)⟩, v.const_le, fun c => key c r le_sup_right⟩

theorem isSum_of_values (s τ : PPoint v.field k) (e : s.Fixes v.const) (h : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y →
    (v.const (s Y) ∧ q Y = p (s Y)) ∧ (v.field (τ Y) ∧ r Y = p (τ Y)) ∧ ∀ g : G, v.val (g • v.base) (τ Y) = s (v.tr g Y)) : v.IsSum p q r := by
  refine IsSum.comp (a := (SitedFieldEmbedding.id k).toPoint.toPPoint _) (b := s) (c := τ) (fun ι _ X Y Z c x y z l => ?_) p
    fun ι _ Y y => ⟨⟨y, rfl⟩, (h ι Y y).1.imp_left (v.const_le ·), (h ι Y y).2.1⟩
  refine rk_le_of_orbit (y := v.base) v x (v.const_le (h ι Y y).1.1) (h ι Z z).2.1.1 fun g => ?_
  have a := v.const_val (v.rational_base.smul g) x
  have f := v.const_le a
  grw [v.val_const _ (h ι Y y).1.1, (h ι Z z).2.2, ← e.eq a, s.sup_le f y, s.rk_sup_le (v.field.sup f y) (v.field_tr g z)]
  exact rk_le_of_orbit (y := v.base) v f y (v.field_tr g z) fun g' => by rw [v.val_const _ a, v.val_tr _ _ z, ← mul_smul]; exact l g g'

variable (v σ) in
theorem exists_complete_rich_field : ∃ (F' : Lin) (_ : Tensor F') (_ : Complete F') (_ : IsRich F') (N : SubField F) (j : PartialFieldEmb N F'),
    ∀ p : PPoint v.field F, p.Extends σ → ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : k.Sub ι⦄, v.field Y → N (p Y) :=
  let i := udiag (hyperfilter ℕ) F
  let N := old (i.compPartialFieldEmb σ).range
  have l : (i.compPartialFieldEmb σ).range ≤ N := fun _ _ _ ⟨_, c, e⟩ => e ▸ v.rich.compatible_with_map (i.compPartialFieldEmb σ) le_rfl (fun _ _ X c => ⟨X, c, rfl⟩) c (v.field_le_overfield_const (v.const_le c))
  ⟨_, _, inferInstance, ((v.rich.range _).hasPackingsAndSwaps_of_le_of_le l le_rfl).isRich_lin, N.preimage i, N.toLin.comp (i.toPartialFieldEmb _) fun _ _ _ => id, fun p e _ _ _ y =>
    v.rich.value_mem_overfield (y := p.push i) (σ := i.compPartialFieldEmb σ) ⟨e.le, fun c => congrArg (i ·) (e.eq c)⟩ (fun _ _ X c => ⟨X, c, rfl⟩) y (v.field_le_overfield_const y)⟩

variable [C.IsLine]

variable (v σ) in
theorem exists_change [NoncompactSpace G] [Complete F] [IsRich F] (r : v.Rational y) :
    ∃ C' : Curve F G G, C'.IsLine ∧ C'.IsFull ∧ ∀ T ∈ v.frames, ∃ U ∈ C'.frames, ValueAt σ.toPPoint y 1 T U := by
  have h (T) (m : T ∈ v.frames) : ∃ U, (T.restrict (orbitHom G y) (orbit_injective C _)).HasValue σ.toPPoint U := have c := r T m
    ⟨⟨fun ψ => σ (T.K (ψ.about y)), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun ψ => σ.toPPoint.on (c ψ) (T.on_K _),
      fun ψ => by simp [σ.rk_eq (c ψ), T.rk_K], fun ψ φ => by rw [about_sup (C.smul_injective _), T.K_sup, σ.map_inf (c ψ) (c φ)]⟩,
      by simpa using! c, rfl, rfl, rfl, by simp⟩
  obtain ⟨C', l, f, mem⟩ := IsLine.specialise (C := C.restrict (orbitHom G y) (orbit_injective C _)) σ.toPPoint fun w =>
    let ⟨T, m, l, o⟩ := v.wide w; ⟨_, ⟨T, m, rfl⟩, l, h T ⟨m, o⟩⟩
  exact ⟨C', l, f, fun T m => (h T m).imp fun U h => ⟨(mem _ ⟨T, m.1, rfl⟩ U h).1, r T m, h.width, h.unit, h.sites, by simp [h.K, show orbitHom G y 1 = y from one_smul G y]⟩⟩

theorem IsSum.virtualPoint_unique_of_rich [Complete F] [IsRich F] (h : v.IsSum p q r) (h' : v.IsSum p q r') (x : q.Extends σ) (n : ¬v.IsInfty q) (y : v.field Y) : r Y = r' Y := by
  have := noncompact_of_points G P
  obtain ⟨C', _, -, all⟩ := v.exists_change σ v.rational_base
  replace all (T) (m : T ∈ v.frames) : ∃ U ∈ C'.frames, ValueAt q v.base 1 T U := (all T m).imp fun _ ⟨u, h⟩ =>
    ⟨u, fun ψ => v.const_le (m.2 ψ), h.width, h.unit, h.sites, fun ψ => (h.K ψ).trans (x.eq (m.2 ψ)).symm⟩
  refine v.eq_of_frames (h.extends x).2 (h'.extends x).2 (fun T m ψ => ?_) y
  obtain ⟨U, u, a⟩ := exists_point_frame x n v.rational_base (C'.smul_injective 1) (fun w => let ⟨T, m, l, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, l, all T ⟨m, o⟩⟩) m
  obtain ⟨V, w, b⟩ := exists_generic_frame v v.rational_base m
  have c : ValueAt q v.base 1 V U := ⟨fun ψ => b.K ψ ▸ v.field_K m ψ, a.width.trans b.width.symm, a.unit.trans b.unit.symm, a.sites.trans b.sites.symm,
    fun ψ => (a.K ψ).trans (congrArg (q ·) (b.K ψ).symm)⟩
  have f := v.field_K m
  suffices rk (T.K (ψ.about v.pt)) ≤ rk (r (T.K (ψ.about v.pt)) ⊓ r' (T.K (ψ.about v.pt))) from
    (r.eq_of_ge (f ψ) inf_le_left this).trans (r'.eq_of_ge (f ψ) inf_le_right this).symm
  have t (r : PPoint v.field F) := r.tendsto (.of_forall fun _ => f _) (f ψ) (tendsto_K_lower T ψ v.pt)
  refine ge_of_tendsto ((continuous_rk.tendsto _).comp ((t r).inf_nhds (t r'))) (eventually_nhdsWithin_of_forall fun δ z => ?_)
  obtain ⟨β, z, box⟩ := (thin_mass_pos.and (ψ.thin_isBox (P := P) z)).exists
  rw [T.rk_K, Divisor.mass_about, ← a.unit, ← a.width]
  refine le_rk_of_boxes u (a.sites ▸ (On _).inf (r.on (f _) (T.on_K _)) (r'.on (f _) (T.on_K _))) z fun W => ?_
  obtain ⟨T', m', rfl, d⟩ := v.exists_frame W T.countable
  obtain ⟨U', u', a'⟩ := all T' m'
  have f' := v.field_K m' β
  have d' : Disjoint V.sites T'.sites := b.sites ▸ d.symm
  have D := mem_D w ⟨T', m'.1, .refl _⟩ d' c.mem a'.mem ψ
  have i (E E') := On.indep (T.on_K E) (T'.on_K E') d.symm
  have key {r} (h : v.IsSum p q r) : U.D U' ψ ≤ r (T.K ((ψ.lower δ).about v.pt)) ⊔ p (T'.K (β.about v.pt)) := by
    rw [← C.full.lineFamily.value_D c a' w ⟨T', m'.1, .refl _⟩ u ⟨U', u', .refl _⟩ d']
    refine sup_eq_left.1 (eq_of_le_of_rk_le le_sup_left ?_).symm
    rw [sup_assoc, sup_comm]
    refine h _ _ _ _ _ f' D (f _) fun g g' => ?_
    have l := (V.D_le_box T' (box (g • v.base))).trans (sup_le_sup inf_le_left inf_le_right)
    have c := m'.2.smul g β
    rw [← Divisor.about_about, b.K] at l
    replace l := (v.val (g' • v.base)).mono D (v.field.sup (f _) (v.const_le c)) l
    rw [PPoint.map_sup_of_indep _ (f _) (v.const_le c) (i ..), v.val_const _ c, v.val_K _ m, Divisor.about_about, ← mul_smul] at l
    rw [v.val_K _ m, v.val_K _ m', sup_comm, ← sup_assoc, sup_of_le_left l, eq_sub_of_add_eq (rk_sup_add_inf ..), eq_sub_of_add_eq (rk_sup_add_inf ..), (i ..).rk_inf,
      (On.indep (r.on (f _) (T.on_K _)) (p.on f' (T'.on_K _)) d.symm).rk_inf, r.rk_eq (f _), p.rk_eq f']
    simp [Frame.rk_K]
  have j (r : PPoint v.field F) := On.indep (r.on (f (ψ.lower δ)) (T.on_K _)) (p.on f' (T'.on_K _)) d.symm
  exact ⟨U', ⟨U', u', .refl _⟩, a'.width.ge, a.sites ▸ a'.sites ▸ d.symm, _, (point_K_le (h.extends x).1 m' β).trans (a'.K_zero.trans (x.eq m'.2.K_zero)).ge,
    a'.sites ▸ p.on f' (T'.on_K _), by simp [p.rk_eq f', T'.rk_K, a'.unit, a'.width], (le_inf (key h) (key h')).trans (by simpa using (inf_sup_pow (j r) (j r')).ge)⟩

theorem IsSum.unique (h : v.IsSum p q r) (h' : v.IsSum p q r') (x : q.Extends σ) (n : ¬v.IsInfty q) (y : v.field Y) : r Y = r' Y := by
  obtain ⟨F', _, _, _, N, j, m⟩ := v.exists_complete_rich_field σ
  have key {r} (h' : v.IsSum p q r) : v.IsSum (j.toPPoint.comp p (m p (h.extends x).1)) (j.toPPoint.comp q (m q x)) (j.toPPoint.comp r (m r (h'.extends x).2)) :=
    h'.comp j.toPPoint fun _ _ _ y => ⟨⟨m p (h.extends x).1 y, rfl⟩, ⟨m q x y, rfl⟩, m r (h'.extends x).2 y, rfl⟩
  exact (j.eq_iff (m r (h.extends x).2 y) (m r' (h'.extends x).2 y)).1 <| (key h).virtualPoint_unique_of_rich (σ := j.comp σ fun _ _ _ c => x.eq c ▸ m q x (v.const_le c)) (key h')
    ⟨x.le, fun c => congrArg (j ·) (x.eq c)⟩ (fun h => n fun ι _ Y y => (j.eq_iff (m q x y) (m q x (v.const_le (v.const_infty y)))).1 (h ι Y y)) y

theorem IsSum.reflect (h : v.IsSum p q r) (τ : PPoint v.field k) (e : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y →
    v.field (τ Y) ∧ p' Y = p (τ Y) ∧ ∀ g : G, v.val (g • v.base) (τ Y) = v.val (g⁻¹ • v.base) Y) : v.IsSum p' r q := fun ι _ X Y Z c x y z l => by
  obtain ⟨f, e, t⟩ := e ι X x
  rw [e, sup_right_comm]
  exact h ι _ Z Y c f z y fun g g' => by simpa [t, sup_right_comm] using l g⁻¹ (g * g')

theorem IsSum.cancel [Divisible G] (h : v.IsSum p q r) (h' : v.IsSum p' q r) (x : q.Extends σ) (n : ¬v.IsInfty q) (y : v.field Y) : p Y = p' Y := by
  obtain ⟨e, m, pow⟩ := Divisible.out (G := G) (m := -1) (by simp)
  obtain ⟨τ, f, t⟩ := v.exists_endo (.of_pow m pow) v.rational_base v.rational_base
  have key {p} (h : v.IsSum p q r) : v.IsSum r (q.comp τ.toPPoint fun _ _ _ y => (t y).1) p :=
    (h.symm.reflect τ.toPPoint fun _ _ _ y => ⟨(t y).1, rfl, by simpa [pow] using (t y).2.2.2⟩).symm
  refine (key h).unique (σ := σ) (key h') ⟨x.le, fun c => (congrArg (q ·) (f.eq c)).trans (x.eq c)⟩ (fun i => n fun ι _ Y y => ?_) y
  have e : τ (τ Y) = Y := eq_of_orbit (y := v.base) v (t (t y).1).1 y fun g => by simp [(t (t y).1).2.2.2, (t y).2.2.2, pow]
  have i : q (τ (τ Y)) = q (τ.toPPoint _) := i ι _ (t y).1
  rwa [e, (t y).2.2.1, f.eq (v.const_infty y)] at i

theorem IsSum.isInfty_iff [Divisible G] (h : v.IsSum p q r) (x : q.Extends σ) (n : ¬v.IsInfty q) : v.IsInfty r ↔ v.IsInfty p := by
  have := noncompact_of_points G P
  obtain ⟨g, z⟩ := (Set.ne_univ_iff_exists_notMem _).1 (isCompact_singleton (x := (1 : G))).ne_univ
  have key {p' r'} (a : v.Moves g p p') (b : v.Moves g r r') : v.IsSum p' q r' := fun ι _ X Y Z c x y z l => by
    rw [a ι X x, b ι Z z]
    exact h ι _ Y _ c (v.field_tr g x) y (v.field_tr g z) fun u u' => by simpa only [v.val_tr _ _ x, v.val_tr _ _ z, mul_smul] using l (g * u) u'
  have m (p : PPoint v.field F) : v.Moves g p (p.comp (v.tr g).toPPoint fun _ _ _ => v.field_tr g) := fun _ _ _ _ => rfl
  exact ⟨fun i => isInfty_of_moves (h.extends x).1 z fun _ _ _ => h.cancel (key (m p) fun _ _ _ y => (i.tr g y).symm) x n,
    fun i => isInfty_of_moves (h.extends x).2 z fun _ _ _ => h.unique (key (fun _ _ _ y => (i.tr g y).symm) (m r)) x n⟩

end Var
end Maass.Curve
