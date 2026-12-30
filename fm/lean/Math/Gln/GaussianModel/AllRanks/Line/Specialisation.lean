import Gln.GaussianModel.AllRanks.Line.TranslationFixedPoint

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Filter Topology Function

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P P' ι : Type} [Finite ι] [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {C : Maass.Curve k G P} {C' : Maass.Curve k' G P'} {T T' : Frame k G P} {N : SubField k} {x : Maass.PPoint N k'} {o y : P} {o' : P'} {X Y Z : k.Sub ι}

structure _root_.Maass.Frame.HasValue (T : Frame k G P) (x : Maass.PPoint N k') (U : Frame k' G P) : Prop where
  mem (E) : N (T.K E)
  width : U.width = T.width
  unit : U.unit = T.unit
  sites : U.sites = T.sites
  K (E) : U.K E = x (T.K E)

section
variable {U U' : Frame k' G P} (h : T.HasValue x U)
include h

theorem _root_.Maass.Frame.HasValue.sub (E) : (T.sub E).HasValue x (U.sub E) := ⟨fun _ => h.mem _, by simp [h.width], h.unit, h.sites, fun _ => h.K _⟩

theorem _root_.Maass.Frame.HasValue.move (g) : (T.move g).HasValue x (U.move g) :=
  ⟨fun E => N.perm_mem g (h.mem E), h.width, h.unit, congrArg (g '' ·) h.sites, fun E => by simp [h.K, x.map_perm g (h.mem E)]⟩

theorem _root_.Maass.Frame.HasValue.valueAt (o) : ValueAt x o o T U := ⟨fun _ => h.mem _, h.width, h.unit, h.sites, fun _ => h.K _⟩

theorem Meet.value [Complete k] [Complete k'] (h' : T'.HasValue x U') (m : Meet T T') : Meet U U' := by
  have d : Disjoint U.sites U'.sites := h.sites ▸ h'.sites ▸ m.disjoint
  refine m.of_boxes d h.width h'.width fun s => ?_
  have n : N (boxes T T' s) := N.inf (N.inf (h.mem 0) (h'.mem 0)) (N.finsetInf fun _ _ => N.sup (N.inf (h.mem _) (h'.mem _)) (N.inf (h.mem _) (h'.mem _)))
  have l : x (boxes T T' s) ≤ U.K 0 ⊓ U'.K 0 := h.K 0 ▸ h'.K 0 ▸ (x.mono n (N.inf (h.mem 0) (h'.mem 0)) inf_le_left).trans (x.inf_le (h.mem 0) (h'.mem 0))
  rw [h.unit, h'.unit, ← x.rk_eq n]
  refine div_le_div_of_nonneg_right (rk_mono (le_inf l (Finset.le_inf fun a i => ?_))) (mul_pos T.unit_pos T'.unit_pos).le
  rw [U.box_eq U' d, h.K a.1, h'.K a.2, ← x.map_sup_of_indep (h.mem _) (h'.mem _) (On.indep (T.on_K _) (T'.on_K _) m.disjoint)]
  exact le_inf (x.mono n (N.sup (h.mem _) (h'.mem _)) (inf_le_of_right_le ((Finset.inf_le i).trans (sup_le_sup inf_le_left inf_le_right)))) l

end

variable (G) in
def orbitHom (o : P) : G →[G] P := ⟨(· • o), fun g h => mul_smul g h o⟩

@[simp] theorem push_orbit (ψ : Profile G) (h) : ψ.push (orbitHom G o) h = ψ.about o := by
  simpa [show ψ.about (1 : G) = ψ by ext; simp, show orbitHom G o 1 = o from one_smul G o] using Divisor.push_about (orbitHom G o) h ψ 1

def limitEmb {I : Type} [Countable I] (𝒰 : Ultrafilter I) (p : I → Maass.PPoint N k')
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : k.Sub ι⦄, N X → N Y → Tendsto (fun i => exc (p i X) (p i Y)) 𝒰 (𝓝 (exc X Y))) : PartialFieldEmb N (FieldUltrapower 𝒰 k') :=
  (Maass.PPoint.ulim 𝒰 p).toPartialFieldEmb fun _ _ X Y a b => by
    have : exc X Y = exc (Maass.PPoint.ulim 𝒰 p X) (Maass.PPoint.ulim 𝒰 p Y) := tendsto_nhds_unique (h a b) (tendsto_exc_ultralimit 𝒰 (p · X) (p · Y))
    rw [exc, exc, (Maass.PPoint.ulim 𝒰 p).rk_eq b] at this; linarith

@[simp] theorem limitEmb_apply {I : Type} [Countable I] (𝒰 : Ultrafilter I) (p : I → Maass.PPoint N k') (h) : limitEmb 𝒰 p h X = ulim 𝒰 (p · X) := rfl

variable [Complete k] [IsRich k] [Complete k'] [IsRich k']

theorem exists_farEmb (v : C.Var) (y : P) : ∃ (g : ℕ → G) (j : PartialFieldEmb v.field (FieldUltrapower (hyperfilter ℕ) k)),
    ∀ {ι : Type} [Finite ι] (X : k.Sub ι), j X = ulim _ fun n => v.val (g n • y) X :=
  let ⟨g, t⟩ := exists_tendsto_far G y
  ⟨g, limitEmb _ (fun n => v.val (g n • y)) fun _ _ _ _ a b => (v.tendsto_excess_value a b).comp (t.mono_left Nat.hyperfilter_le_atTop), fun _ => rfl⟩

theorem eq_of_orbit (v : C.Var) (a : v.field X) (b : v.field Y) (h : ∀ g : G, v.val (g • y) X = v.val (g • y) Y) : X = Y :=
  let ⟨_, j, e⟩ := exists_farEmb v y; (j.eq_iff a b).1 (by simp only [e, h])

theorem rk_le_of_orbit (v : C.Var) (a : v.field X) (b : v.field Y) (c : v.field Z) {r : ℝ} (h : ∀ g : G, rk (v.val (g • y) X ⊔ v.val (g • y) Y ⊔ v.val (g • y) Z) ≤ r) :
    rk (X ⊔ Y ⊔ Z) ≤ r := by
  obtain ⟨g, j, e⟩ := exists_farEmb v y
  rw [← j.rk_eq (v.field.sup (v.field.sup a b) c), j.map_sup (v.field.sup a b) c, j.map_sup a b, e, e, e, ← ultralimit_sup, ← ultralimit_sup]
  exact rk_ultralimit_le (.of_forall fun _ => h _)

theorem _root_.Maass.Curve.exists_ultralimit_frame {I : Type} (𝒰 : Ultrafilter I) {T : I → Frame k G P} {w u : ℝ} (m : ∀ᶠ i in 𝒰, T i ∈ C.frames) (c : (⋃ i, (T i).sites).Countable)
    (hw : Tendsto (fun i => (T i).width) 𝒰 (𝓝 w)) (hu : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 u)) (p : 0 < u) :
    ∃ U ∈ (C.map (udiag 𝒰 k)).full.frames, U.width = w ∧ U.unit = u ∧ U.sites = ⋃ i, (T i).sites ∧ ∀ E, U.K E = ulim 𝒰 fun i => (T i).K E := by
  have o (E i) := On.mono ((T i).on_K E) (Set.subset_iUnion (fun i => (T i).sites) i)
  have _ (E) : HasLim fun i => (T i).K E := .of_on c (o E)
  obtain ⟨V, n, l⟩ := C.unbounded (w + 1)
  obtain ⟨A, -, a, -⟩ := (C.ground (Points.nonempty G).some).exists_div 0 zero_le_one
  have near := hw.eventually_le_const ((lt_add_one w).trans_le l)
  replace l : w ≤ V.width := by linarith
  refine ⟨⟨fun E => ulim 𝒰 fun i => (T i).K E, w, u, _, p, c, fun E => on_ultralimit (.of_forall (o E)),
    fun E => rk_ultralimit_eq (by simpa only [Frame.rk_K] using hu.mul ((hw.sub_const _).max tendsto_const_nhds)), by simp [Frame.K_sup]⟩,
    ⟨_, ⟨_, C.sub_mem n ((V.width - w) • A), rfl⟩, ?_⟩, rfl, rfl, rfl, fun _ => rfl⟩
  refine .isCopy_of_ultralimit (T := fun i => V.sub ((V.width - (T i).width) • A)) (U := T) ((m.and near).mono fun i h => C.isCopy (C.sub_mem n _) h.1 (by simp [a, h.2]))
    (V.countable.mono (by simp)) c (by simpa [a, l] using hw.congr' (near.mono fun i h => by simp [h])) hw tendsto_const_nhds hu fun E => ⟨fun _ => E, ?_, rfl⟩
  have : HasLim fun i => (V.sub ((V.width - (T i).width) • A)).K E := .of_on V.countable fun _ => V.on_K _
  refine (ultralimit_eq_diagonal_iff.2 (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (mul_zero V.unit ▸ (tendsto_iff_dist_tendsto_zero.1 hw).const_mul V.unit)))).symm
  have key (s t : ℝ) (l : s ≤ t) : dist (V.K (t • A + E)) (V.K (s • A + E)) ≤ V.unit * (t - s) := by
    rw [dist_of_le (V.K_anti (Divisor.le_def.2 fun y => by simpa using mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (A.nonneg y)))]
    simp only [V.rk_K, ← mul_sub, mul_le_mul_iff_right₀ V.unit_pos, Divisor.mass_add, Divisor.mass_smul, a]; grind
  obtain h | h := le_total (T i).width w
  · exact (key _ _ (by linarith)).trans (by simp [Real.dist_eq, abs_of_nonpos, h])
  · exact (dist_comm ..).trans_le ((key _ _ (by linarith)).trans (by simp [Real.dist_eq, abs_of_nonneg, h]))

variable [C.IsAdditive]

theorem _root_.Maass.Curve.IsAdditive.transfer (z : C'.bound = 0) (f : Injective fun g : G => g • o')
    (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, ValueAt x o o' T U) :
    C'.IsAdditive ∧ ∀ T ∈ C.frames, ∀ U ∈ C'.frames, ValueAt x o o' T U → ∀ e, C'.KernelAtInfinity U e = x (C.KernelAtInfinity T e) :=
  Curve.IsAdditive.transfer_of_mem z f (fun _ m => Curve.kernelAtInfty_mem_subField m fun w => let ⟨T, m, l, _, _, h⟩ := wide w; ⟨T, m, l, h.mem⟩) wide

omit [Complete k] [IsRich k] in
theorem valueAt_restrict (i : P' →[G] P) (h) (T : Frame k G P) (o') : ValueAt ((SitedFieldEmbedding.id k).toPoint.toPPoint ⊤) (i o') o' T (T.restrict i h) :=
  ⟨fun _ => trivial, rfl, rfl, rfl, fun ψ => congrArg T.K (Divisor.push_about ..)⟩

variable (C) in
include C in
theorem orbit_injective (o : P) : Injective (orbitHom G o) := C.smul_injective o

instance (i : P' →[G] P) (h) : (C.restrict i h).IsAdditive := have o : P' := (Points.nonempty G).some
  (Curve.IsAdditive.transfer (C := C) (C' := C.restrict i h) (o' := o) (Curve.IsAdditive.bound_eq (C := C)) (fun _ _ e => C.smul_injective (i o) (by simpa using congrArg i e)) fun w =>
    (C.unbounded w).imp fun T m => ⟨m.1, m.2, _, ⟨T, m.1, rfl⟩, valueAt_restrict i h T o⟩).1

theorem _root_.Maass.Frame.HasValue.mem_full {C' : Maass.Curve k' G P} {U} (h : T.HasValue x U) (m : T ∈ C.frames)
    (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, T.HasValue x U) : U ∈ C'.full.frames :=
  mem_of_meet (J := {U // ∃ T ∈ C.frames, T.HasValue x U}) Subtype.val (fun w => let ⟨T, m, l, U, u, h⟩ := wide w; ⟨⟨U, T, m, h⟩, l.trans h.width.ge, u⟩)
    (fun ⟨_, T, m, h⟩ ⟨_, T', m', h'⟩ => (Site.exists_disjoint T'.countable T.countable).imp fun g d E E' =>
      .value (h.sub E) ((h'.move g).sub E') (Curve.meet (C.sub_mem m E) (C.sub_mem (C.move_mem m' g) E') d)) ⟨U, T, m, h⟩

theorem exists_value (f : Injective fun g : G => g • o') (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, ValueAt x o o' T U) (m : T ∈ C.frames) (n : T.Over N o)
    (sup : ∀ ψ φ : Profile G, x (T.K ((ψ ⊔ φ).about o)) = x (T.K (ψ.about o)) ⊓ x (T.K (φ.about o))) : ∃ U ∈ C'.full.frames, ValueAt x o o' T U := by
  have := noncompact_of_points G P
  replace f : Injective (orbitHom G o') := f
  let D := C.restrict (orbitHom G o) (orbit_injective C o)
  let U : Frame k' G G := ⟨fun ψ => x (T.K (ψ.about o)), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun ψ => x.on (n ψ) (T.on_K _),
    fun ψ => by simp [x.rk_eq (n ψ), T.rk_K], sup⟩
  have h : (T.restrict _ (orbit_injective C o)).HasValue x U := ⟨by simpa using! n, rfl, rfl, rfl, by simp [U]⟩
  obtain ⟨_, ⟨V, u, rfl⟩, c⟩ := h.mem_full (C := D) (C' := C'.restrict _ f) ⟨T, m, rfl⟩ fun w => let ⟨T, m, l, U, u, h⟩ := wide w
    ⟨_, ⟨T, m, rfl⟩, l, _, ⟨U, u, rfl⟩, by simpa using! h.mem, h.width, h.unit, h.sites, by simpa using h.K⟩
  obtain ⟨V, u, e⟩ := C'.exists_extend _ f u c
  exact ⟨V, u, n, congr(Frame.width $e), congr(Frame.unit $e), congr(Frame.sites $e), fun ψ => by simpa using congr(Frame.K $e ψ)⟩

omit [Complete k] [IsRich k] in
variable (C) in
include C in
theorem smul_about (g : G) (ψ : Profile G) (y : P') : g • ψ.about y = ψ.about (g • y) := by
  rw [Divisor.translate_about, ← Divisor.about_about]; congr 1; ext u; simp [Curve.IsAdditive.comm C u]

theorem exists_generic_frame (v : C.Var) (r : v.Rational y) (m : T ∈ v.frames) : ∃ U ∈ C.full.frames, ValueAt ((SitedFieldEmbedding.id k).toPoint.toPPoint ⊤) v.pt y T U := by
  obtain ⟨g, j, e⟩ := exists_farEmb v y
  obtain ⟨V, n, w, u, s, K⟩ := Curve.exists_ultralimit_frame (hyperfilter ℕ) (T := fun n => T.translate (g n)) (.of_forall fun _ => C.translate_mem m.1 _)
    (Set.countable_iUnion fun _ => T.countable) tendsto_const_nhds tendsto_const_nhds T.unit_pos
  replace K (ψ : Profile G) : V.K (ψ.about y) = j (T.K (ψ.about v.pt)) := by simp [K, e, v.val_K _ m, smul_about C]
  have inv {X : k.Sub Unit} (f : v.field X) : j.symm.toPPoint (j X) = X := j.symm_apply_apply f
  obtain ⟨U, n, h⟩ := exists_value (x := j.symm.toPPoint) (C' := C) (o := y) (C.smul_injective y) (fun w => by
    obtain ⟨T, m, l, o⟩ := v.wide w
    have c := r T ⟨m, o⟩
    have K (ψ : Profile G) : (T.map (udiag _ k)).K (ψ.about y) = j (T.K (ψ.about y)) := by simp [e, v.val_const _ (c ψ)]
    exact ⟨_, ⟨_, ⟨T, m, rfl⟩, .refl _⟩, l, T, m, fun ψ => ⟨_, v.const_le (c ψ), (K ψ).symm⟩, rfl, rfl, rfl, fun ψ => by rw [K, inv (v.const_le (c ψ))]⟩)
    n (fun ψ => ⟨_, v.field_K m ψ, (K ψ).symm⟩) fun ψ φ => by simp only [K, inv (v.field_K m _)]; rw [about_sup (C.smul_injective _), T.K_sup]
  exact ⟨U, n, fun _ => trivial, h.width.trans w, h.unit.trans u, h.sites.trans (s.trans (Set.iUnion_const _)), fun ψ => by rw [h.K, K, inv (v.field_K m ψ)]; rfl⟩

theorem exists_point_frame {v : C.Var} {σ : PartialFieldEmb v.const k'} {p : Maass.PPoint v.field k'} (e : p.Extends σ) (n : ¬v.IsInfty p) (r : v.Rational y)
    (f : Injective fun g : G => g • o') (wide : ∀ w, ∃ T ∈ v.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, ValueAt p y o' T U) (m : T ∈ v.frames) :
    ∃ U ∈ C'.full.frames, ValueAt p v.pt o' T U := by
  obtain ⟨V, u, h⟩ := exists_generic_frame v r m
  obtain ⟨U, u, h'⟩ := exists_value (C := C.full) f (fun w => (wide w).imp fun T => And.imp_left fun m => ⟨T, m.1, .refl T⟩) u (fun ψ => h.K ψ ▸ v.field_K m ψ)
    fun ψ φ => by simp only [h.K]; exact Curve.Var.point_K_sup e n m ψ φ
  exact ⟨U, u, v.field_K m, h'.width.trans h.width, h'.unit.trans h.unit, h'.sites.trans h.sites, fun ψ => (h'.K ψ).trans (congrArg (p ·) (h.K ψ))⟩

structure Pt.Shifts {b : Values.Big C} (x : Pt b) (o : P) (T U : Frame k G P) : Prop where
  width : U.width = T.width
  unit : U.unit = T.unit
  sites : U.sites = T.sites
  K (ψ : Profile G) : U.K (ψ.about o) = x.K T ψ

theorem Pt.exists_shifts {b : Values.Big C} [b.C'.IsAdditive] {x : Pt b} (n : ¬b.u.IsInfty x.point) (o : P) (m : T ∈ C.frames) : ∃ U ∈ C.full.frames, x.Shifts o T U :=
  let ⟨U, u, h⟩ := exists_point_frame (C' := C) x.extends n (b.rational o) (C.smul_injective o) (fun w => let ⟨T, m, l⟩ := C.unbounded w
    ⟨_, b.mem m, b.e.width_eq m ▸ l, T, m, fun _ => b.field _, (b.e.width_eq m).symm, (b.e.unit_eq m).symm, (b.e.sites_eq m).symm, by simp [b.e.K_about m]⟩) (b.mem m)
  ⟨U, u, h.width.trans (b.e.width_eq m), h.unit.trans (b.e.unit_eq m), h.sites.trans (b.e.sites_eq m), h.K⟩

theorem Pt.finite_actual (b : Values.Big C) [b.C'.IsAdditive] (y : P) : ¬b.u.IsInfty (actual b y).point := fun h =>
  b.u.not_isInfty_val (b.e.pt y) fun ι _ Y f => by rw [← emb_actual, ← emb_actual]; exact congrArg _ (h ι Y f)

variable (C) in
structure Origin extends Values.Big C where
  o : P
  base_eq : u.base = e.pt o
  bound_eq : C'.bound = C.bound
  nhd_eq : C'.nhd = C.nhd

instance (b : Origin C) : b.C'.IsAdditive := b.e.isAdditive b.bound_eq

omit [C.IsAdditive] in
variable (C) in
theorem exists_origin (o : P) : ∃ b : Origin C, b.o = o := by
  obtain ⟨Ω, _, _, _, P', _, _, C', e, v, b, n, g, f, s, r⟩ := C.exists_var o
  exact ⟨⟨⟨Ω, P', C', e, v, congr(Curve.Ground.const $g), fun _ => f ▸ trivial, fun m => s ▸ ⟨_, m, rfl⟩, r⟩, o, congr(Curve.Ground.base $g), b, n⟩, rfl⟩

theorem isCopy_orbit [NoncompactSpace G] (m : T ∈ C.frames) (m' : T' ∈ C.frames) (w : T'.width = T.width) (y o : P) :
    (T.restrict (orbitHom G y) (orbit_injective C y)).IsCopy (T'.restrict (orbitHom G o) (orbit_injective C o)) := by
  obtain ⟨b, -⟩ := exists_origin C o
  obtain ⟨U, u, h⟩ := Pt.exists_shifts (Pt.finite_actual b.toBig y) o m
  exact (C.full.isCopy u ⟨T', m', .refl _⟩ (w.trans h.width.symm)).relabel (·.about o) (by simp) w (by simp [h.K, Pt.actual_K m]) (by simp)

end Grand.Line
