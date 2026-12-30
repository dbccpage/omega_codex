import Gln.GaussianModel.AllRanks.Line.PointAtInfinity
import Gln.GaussianModel.AllRanks.Line.CountableProfiles

noncomputable section
namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology MeasureTheory

variable {k k' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {G : HaarGroup} {P P' ι : Type} [Finite ι] [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {C : Curve k G P} {C' : Curve k' G P'} {T : Frame k G P} {N : SubField k} {e : G ≃ₜ* G} {x y : P}

structure _root_.Grand.Line.KernelsCorrespond (e : G ≃ₜ* G) (x y : P) (T U : Frame k G P) : Prop where
  width : U.width = T.width
  K (ψ : Profile G) : U.K (ψ.about y) = T.K ((ψ.image e).about x)

def _root_.Grand.Line.dilate (T : Frame k G G) (e : G ≃ₜ* G) (p : MeasurePreserving e) : Frame k G G :=
  ⟨fun ψ => T.K (ψ.image e), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _, fun ψ => by simp [T.rk_K, ψ.mass_image p],
    fun ψ φ => by rw [← T.K_sup]; congr 1; ext; simp⟩

omit [Complete k] [IsRich k] in
theorem _root_.Grand.Line.KernelsCorrespond.of_restrict [NoncompactSpace G] {U : Frame k G P} {i j p}
    (r : U.restrict (orbitHom G y) j = dilate (T.restrict (orbitHom G x) i) e p) : KernelsCorrespond e x y T U :=
  ⟨congr(Frame.width $r), fun ψ => by simpa [dilate] using congr(Frame.K $r ψ)⟩

theorem _root_.Grand.Line.KernelsCorrespond.exists_frame [C.IsAdditive] {V V' o} (h : KernelsCorrespond e o o V V') (p : MeasurePreserving e) (v : V ∈ C.full.frames) (v' : V' ∈ C.full.frames)
    (m : T ∈ C.frames) (l : T.width ≤ V.width) (x y) : ∃ U ∈ C.full.frames, KernelsCorrespond e x y T U ∧ U.unit = T.unit ∧ U.sites = T.sites := by
  have := noncompact_of_points G P
  have m' : T ∈ C.full.frames := ⟨T, m, .refl T⟩
  obtain ⟨φ, w⟩ := exists_sub_width V l o
  let U := dilate (T.restrict _ (orbit_injective C x)) e p
  have c := (isCopy_orbit (C.full.sub_mem v ((φ.image e).about o)) m' (by simpa [φ.mass_image p] using w.symm) o x).relabel (U' := U)
    (U := (V'.sub (φ.about o)).restrict (orbitHom G o) (orbit_injective C o)) (·.image e) (by ext; simp) (by simpa [h.width] using! w.symm)
    (fun ψ => by simp only [Frame.restrict_K, Frame.sub_K, push_orbit, ← Divisor.about_add, h.K]; congr 2; ext; simp) (by simp [U, dilate])
  obtain ⟨W, u, r⟩ := C.exists_extend _ _ m ((isCopy_orbit m' (C.full.sub_mem v' (φ.about o)) (by simpa [h.width] using w) y o).trans c)
  exact ⟨W, u, .of_restrict r, congr(Frame.unit $r), congr(Frame.sites $r)⟩

theorem IsLine.exists_dilate [C.IsLine] {n : ℤ} (p : MeasurePreserving e) (h : ∀ g, e g = g ^ n) (m : T ∈ C.frames) (x y) :
    ∃ U ∈ C.full.frames, KernelsCorrespond e x y T U ∧ U.unit = T.unit ∧ U.sites = T.sites :=
  let ⟨_, u, w, K⟩ := IsLine.dilate p h x T m; KernelsCorrespond.exists_frame ⟨w, K⟩ p ⟨T, m, .refl T⟩ u m le_rfl x y

theorem IsLine.of_wide [C.IsAdditive] (o : P) (h : ∀ n : ℤ, n ≠ 0 → ∀ e : G ≃ₜ* G, MeasurePreserving e → (∀ g, e g = g ^ n) →
    ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C.full.frames, KernelsCorrespond e o o T U) : C.IsLine := ⟨fun {_ e} p n x T m =>
  have := noncompact_of_points G P
  let ⟨V, v, l, _, v', h⟩ := h _ (fun z => isCompact_singleton.ne_univ (Set.eq_univ_of_forall fun g => e.injective (a₁ := g) (a₂ := 1) (by simp [n, z]))) e p n T.width
  let ⟨U, u, d, _⟩ := h.exists_frame p ⟨V, v, .refl V⟩ v' m l x x; ⟨U, u, d.1, d.2⟩⟩

theorem IsLine.transfer [C.IsLine] {x : PPoint N k'} {o : P} {o' : P'} (z : C'.bound = 0) (f : Function.Injective fun g : G => g • o')
    (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, ValueAt x o o' T U) : C'.IsLine := by
  have := (IsAdditive.transfer z f wide).1
  refine .of_wide o' fun n _ e p pow w => ?_
  obtain ⟨T, m, l, U, u, h⟩ := wide w
  obtain ⟨T', m', d, -⟩ := IsLine.exists_dilate p pow m o o
  obtain ⟨U', u', h'⟩ := exists_value (C := C.full) f (fun w => (wide w).imp fun T => And.imp_left fun m => ⟨T, m, .refl T⟩) m' (fun ψ => d.K ψ ▸ h.mem _)
    fun ψ φ => by simp only [d.K, ← h.K]; rw [← U.K_sup, ← about_sup f]; congr 2; ext; simp
  exact ⟨U, u, l.trans h.width.ge, U', u', by rw [h'.width, d.width, h.width], fun ψ => by rw [h'.K, d.K, h.K]⟩

theorem Ext.isLine [C.IsLine] (e : C.Ext C') (b : C'.bound = C.bound) : C'.IsLine := have := e.isAdditive b
  .transfer (C := C) IsAdditive.bound_eq (C'.smul_injective _) fun w => (C.unbounded w).imp fun _ h => ⟨h.1, h.2, _, e.mem h.1, valueAt_ext e h.1 (Points.nonempty G).some⟩

theorem Ext.wide_inv (e : C.Ext C') (o : P) (w) : ∃ U ∈ C'.frames, w ≤ U.width ∧ ∃ T ∈ C.frames, ValueAt e.emb.invOn.toPPoint (e.pt o) o U T :=
  let ⟨T, m, l⟩ := C.unbounded w
  ⟨_, e.mem m, e.width_eq m ▸ l, T, m, fun ψ => ⟨_, trivial, (e.K_about m ψ o).symm⟩, (e.width_eq m).symm, (e.unit_eq m).symm, (e.sites_eq m).symm,
    fun ψ => e.K_about m ψ o ▸ ((e.emb.toPartialFieldEmb ⊤).symm_apply_apply (X := T.K _) trivial).symm⟩

theorem Ext.exists_frame [C'.IsAdditive] (e : C.Ext C') (f : C.IsFull) {U o} (u : U ∈ C'.frames) (h : U.Over e.emb.range (e.pt o)) : ∃ T ∈ C.frames, e.frame T = U := by
  obtain ⟨T, ⟨V, v, c⟩, a⟩ := exists_value (fun _ _ h => C'.smul_injective (e.pt o) (by simpa using congrArg e.pt h)) (e.wide_inv o) u h fun ψ φ => by
    rw [about_sup (C'.smul_injective _), U.K_sup]; exact e.emb.invOn.map_inf (h ψ) (h φ)
  have m := f V v T c
  refine ⟨T, m, Frame.ext (ext_frame_K e m u o fun ψ => ?_) ((e.width_eq m).trans a.width) ((e.unit_eq m).trans a.unit) ((e.sites_eq m).trans a.sites)⟩
  obtain ⟨X, -, x⟩ := h ψ
  rw [a.K, ← x]; exact congrArg (e.emb ·) ((e.emb.toPartialFieldEmb ⊤).symm_apply_apply (X := X) trivial).symm

theorem Ext.isLine_of [C'.IsLine] (e : C.Ext C') (b : C.bound = C'.bound) : C.IsLine := have o : P := (Points.nonempty G).some
  .transfer (C := C') (x := e.emb.invOn.toPPoint) (o := e.pt o) (o' := o) (b.trans IsAdditive.bound_eq)
    (fun _ _ h => C'.smul_injective (e.pt o) (by simpa using congrArg e.pt h)) (e.wide_inv o)

instance [C.IsLine] : C.full.IsLine := (Ext.ofFull C).isLine rfl
instance [C.IsLine] (j : SitedFieldEmbedding k k') : (C.map j).IsLine := (Ext.ofMap C j).isLine rfl
instance [C.IsLine] (b : Origin C) : b.C'.IsLine := b.e.isLine b.bound_eq

instance [C.IsLine] (i : P' →[G] P) (h) : (C.restrict i h).IsLine := .transfer (C := C) IsAdditive.bound_eq ((C.restrict i h).smul_injective _) fun w =>
  (C.unbounded w).imp fun T m => ⟨m.1, m.2, _, ⟨T, m.1, rfl⟩, valueAt_restrict i h T (Points.nonempty G).some⟩

theorem kernelAtInfty_restrict [C.IsAdditive] (i : P' →[G] P) (h) (m : T ∈ C.frames) (e) : (C.restrict i h).KernelAtInfinity (T.restrict i h) e = C.KernelAtInfinity T e :=
  have o : P' := (Points.nonempty G).some
  (IsAdditive.transfer (C := C) (C' := C.restrict i h) IsAdditive.bound_eq ((C.restrict i h).smul_injective o) fun w =>
    (C.unbounded w).imp fun T m => ⟨m.1, m.2, _, ⟨T, m.1, rfl⟩, valueAt_restrict i h T o⟩).2 T m _ ⟨T, m, rfl⟩ (valueAt_restrict i h T o) e

theorem exists_ext_of_wide {C' : Curve k G P'} (i : P →[G] P') (h) (f : C'.IsFull)
    (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, U.width = T.width ∧ ∀ E : Divisor G P, U.K (E.push i h) = T.K E) :
    ∃ e : C.Ext C', e.emb = .id k ∧ e.pt = i := by
  have key (T) (m : T ∈ C.frames) : ∃ U ∈ C'.frames, U.restrict i h = T := by
    obtain ⟨V, v, l, U, u, w, K⟩ := wide T.width
    obtain ⟨E, e⟩ : ∃ E, (V.sub E).width = T.width := let ⟨_, e⟩ := exists_sub_width V l (Points.nonempty G).some; ⟨_, e⟩
    obtain ⟨U, ⟨V, v, c⟩, r⟩ := C'.exists_extend i h (C'.sub_mem u (E.push i h))
      ((C.isCopy (C.sub_mem v E) m e.symm).relabel (U' := T) id rfl (by simpa [w] using e.symm) (by simp [← K]) fun _ => rfl)
    exact ⟨U, f V v U c, r⟩
  have := (C'.unbounded 0).nonempty
  choose! U u r using key
  exact ⟨⟨.id k, i, h, U, u _, r _⟩, rfl, rfl⟩

theorem Var.Hom.infty_eq {G' : HaarGroup} {P' : Type} [MulAction G' P'] [Points G' P'] {C' : Curve k' G' P'} [C.IsAdditive] [C'.IsAdditive] {v : C.Var} {v' : C'.Var}
    {l : G.Level G'} (ρ : v.Hom v' l) {Y : k.Sub ι} (y : v.field Y) : v'.infty (ρ.emb Y) = ρ.emb (v.infty Y) := by
  have := noncompact_of_points G P
  obtain ⟨g, n⟩ := (Set.ne_univ_iff_exists_notMem _).1 (isCompact_singleton (x := (1 : G))).ne_univ
  obtain ⟨g, d, rfl⟩ := l.surjective g
  exact (v.isInfty_of_moves (p := v'.infty.comp ρ.emb.toPPoint fun _ _ _ => ρ.field) (σ := ρ.emb.restrict v.const_le) ⟨v.const_le, fun c => v'.fixes_infty.eq (ρ.const c)⟩ n
    (fun _ _ A a => (v'.infty_tr g (ρ.field a)).symm.trans (congrArg (v'.infty ·) (ρ.tr_eq d a))) ι Y y).trans (v'.fixes_infty.eq (ρ.const (v.const_infty y)))

theorem _root_.Maass.Frame.exists_countable_hasValue (o : ∀ x y : P, ∃ g : G, g • x = y) : ∃ s : Set (Divisor G P), s.Countable ∧
    ∀ {k k' : Lin} [Tensor k] [Tensor k'] {N : SubField k} (T : Frame k G P) (x : PPoint N k'), (∀ E, N (T.K E)) →
      (∀ E ∈ s, ∀ E' ∈ s, rk (T.K E ⊔ T.K E') ≤ rk (x (T.K E) ⊔ x (T.K E'))) → ∃ U, T.HasValue x U := by
  obtain ⟨y⟩ := Points.nonempty G (P := P)
  obtain ⟨s, c, d⟩ := exists_dense G y
  refine ⟨(·.about y) '' s, c.image _, fun T x n h => ⟨⟨fun E => x (T.K E), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun E => x.on (n E) (T.on_K E),
    fun E => (x.rk_eq (n E)).trans (T.rk_K E), fun E E' => ?_⟩, n, rfl, rfl, rfl, fun _ => rfl⟩⟩
  obtain ⟨ψ, rfl⟩ := E.exists_about (x := y) fun z _ => o y z
  obtain ⟨φ, rfl⟩ := E'.exists_about (x := y) fun z _ => o y z
  rw [T.K_sup, x.map_inf_iff (n _) (n _)]
  exact x.map_sup_of_rk (n _) (n _) (d T x (fun _ => n _) (fun ψ a φ b => h _ ⟨ψ, a, rfl⟩ _ ⟨φ, b, rfl⟩) ψ φ)

theorem IsLine.specialise [C.IsLine] (x : PPoint N k') (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U, T.HasValue x U) :
    ∃ C' : Curve k' G P, C'.IsLine ∧ C'.IsFull ∧ ∀ T ∈ C.frames, ∀ U, T.HasValue x U → U ∈ C'.frames ∧ (∀ e, C'.KernelAtInfinity U e = x (C.KernelAtInfinity T e)) ∧
      ∀ T' ∈ C.frames, ∀ U', T'.HasValue x U' → Disjoint T.sites T'.sites → ∀ ψ, U.D U' ψ = x (T.D T' ψ) := by
  obtain ⟨o⟩ := Points.nonempty G (P := P)
  obtain ⟨C', z, f, mem⟩ := Line.exists_curve (J := {U // ∃ T ∈ C.frames, T.HasValue x U}) Subtype.val (fun w => let ⟨T, m, l, U, h⟩ := wide w; ⟨⟨U, T, m, h⟩, l.trans h.width.ge⟩)
    fun ⟨_, T, m, h⟩ ⟨_, T', m', h'⟩ => (Site.exists_disjoint T'.countable T.countable).imp fun g d E E' =>
      .value (h.sub E) ((h'.move g).sub E') (meet (C.sub_mem m E) (C.sub_mem (C.move_mem m' g) E') d)
  have W (w) : ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, ValueAt x o o T U := let ⟨T, m, l, U, h⟩ := wide w; ⟨T, m, l, U, mem ⟨U, T, m, h⟩, h.valueAt o⟩
  exact ⟨C', .transfer z (C.smul_injective o) W, f, fun T m U h => ⟨mem ⟨U, T, m, h⟩, (IsAdditive.transfer z (C.smul_injective o) W).2 T m U (mem ⟨U, T, m, h⟩) (h.valueAt o),
    fun T' m' U' h' d ψ => (C.lineFamily.value_D (h.valueAt o) (h'.valueAt o) m m' (mem ⟨U, T, m, h⟩) (mem ⟨U', T', m', h'⟩) d ψ).symm⟩⟩

end Maass.Curve
