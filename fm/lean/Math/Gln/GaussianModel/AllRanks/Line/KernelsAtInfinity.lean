import Gln.GaussianModel.AllRanks.Line.FrameReduction

noncomputable section
namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] [IsRich k'] {G : HaarGroup} {P P' ι : Type} [Finite ι] [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {C : Curve k G P} {C' : Curve k' G P'} {T T' : Frame k G P} {e : ℝ} {I J : Frame k G P → ℝ → k.Sub Unit}

variable (C) in
theorem isInfinity [C.IsAdditive] : C.IsInfinity C.KernelAtInfinity := by
  have h := Classical.epsilon_spec (IsAdditive.infinity (C := C))
  unfold KernelAtInfinity
  exact ⟨fun m _ _ => h.le m _ (le_max_right ..), fun m _ _ => h.on m _ (le_max_right ..), fun m e p => by rw [max_eq_left p, h.rk_eq m e p],
    fun m _ _ l => h.anti m (by gcongr), fun m g _ => h.move m g _, fun m m' d _ _ _ a b => by simpa [a, b] using h.box m m' d a b,
    fun m m' d _ _ l => by simpa [(Divisor.mass_nonneg _).trans l] using h.bezout m m' d l⟩

omit [Complete k] in
theorem kernelAtInfty_max (T e) : C.KernelAtInfinity T (max e 0) = C.KernelAtInfinity T e := by simp [KernelAtInfinity]

section
variable [C.IsAdditive] (m : T ∈ C.frames)
include m

theorem kernelAtInfty_le (e) : C.KernelAtInfinity T e ≤ T.K 0 := kernelAtInfty_max (C := C) T e ▸ C.isInfinity.le m _ (le_max_right ..)
theorem on_kernelAtInfty (e) : On T.sites (C.KernelAtInfinity T e) := kernelAtInfty_max (C := C) T e ▸ C.isInfinity.on m _ (le_max_right ..)
theorem rk_kernelAtInfty (p : 0 ≤ e) : rk (C.KernelAtInfinity T e) = T.unit * max (T.width - e) 0 := C.isInfinity.rk_eq m e p
theorem kernelAtInfty_antitone : Antitone (C.KernelAtInfinity T) := C.isInfinity.anti m
theorem kernelAtInfty_move (g e) : C.KernelAtInfinity (T.move g) e = perm g (C.KernelAtInfinity T e) := C.isInfinity.move m g e

def lineFlaggedFrame : Flagged k G P := ⟨T, C.KernelAtInfinity T, kernelAtInfty_antitone m, kernelAtInfty_le m, on_kernelAtInfty m, rk_kernelAtInfty m⟩

theorem kernelAtInfty_of_nonpos (p : e ≤ 0) : C.KernelAtInfinity T e = T.K 0 := (lineFlaggedFrame m).I_of_nonpos p

theorem D_zero_eq (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) : T.D T' 0 = T.K 0 ⊓ T'.K 0 := eq_of_le_of_rk_le (T.D_le ..) <| le_of_eq <| by
  rw [IsAdditive.rk_D m m' d, (On.indep (T.on_K 0) (T'.on_K 0) d).rk_inf]; simp [Frame.rk_K]; ring

end

variable (C) in
def familyOver [C.IsAdditive] (N : SubField k) (o : P) (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ T.Over N o) : Line.Family C where
  set := {T | T.toFrame ∈ C.frames ∧ T.Over N o ∧ T.I = C.KernelAtInfinity T.toFrame}
  mem := And.left
  move_mem := fun ⟨m, o, e⟩ g => ⟨C.move_mem m g, o.move g, funext fun _ => by simp [e, kernelAtInfty_move m]⟩
  widths {w} _ := let ⟨T, m, l, h⟩ := wide w; let ⟨ψ, e⟩ := exists_sub_width T l o
    ⟨lineFlaggedFrame (C.sub_mem m _), ⟨C.sub_mem m _, fun φ => by simpa [lineFlaggedFrame, Divisor.about_add] using h (ψ + φ), rfl⟩, e⟩
  cross := fun ⟨m, _, e⟩ ⟨m', _, e'⟩ d => ⟨IsAdditive.rk_D m m' d, e ▸ e' ▸ C.isInfinity.box m m' d⟩

variable (C) in
def lineFamily [C.IsAdditive] : Line.Family C := C.familyOver ⊤ (Points.nonempty G).some fun w => (C.unbounded w).imp fun _ h => ⟨h.1, h.2, fun _ => trivial⟩

theorem flagged_mem_lineFamily [C.IsAdditive] (m : T ∈ C.frames) : lineFlaggedFrame m ∈ C.lineFamily.set := ⟨m, fun _ => trivial, rfl⟩

theorem bezout_lineFamily [C.IsAdditive] : C.lineFamily.Bezout := fun _ _ m m' d _ _ l => m'.2.2 ▸ C.isInfinity.bezout m.1 m'.1 d l

variable [IsRich k]

section
variable [C.IsAdditive]

theorem exists_infinite_pt (b : Values.Big C) : ∃ x : Line.Pt b, (∀ g : G, g • x = x) ∧ ∀ T ∈ C.frames, ∀ ψ : Profile G, x.K T ψ = C.KernelAtInfinity T ψ.mass :=
  (C.lineFamily.exists_pt b).imp fun _ h => ⟨h.1, fun _ m => h.2 _ (flagged_mem_lineFamily m)⟩

theorem _root_.Grand.Line.Family.kernelAtInfinity_toFrame (𝓕 : Line.Family C) {T} (t : T ∈ 𝓕.set) (e) : C.KernelAtInfinity T.toFrame e = T.I e := by
  obtain l | p := le_total e 0
  · rw [kernelAtInfty_of_nonpos (𝓕.mem t) l, T.I_of_nonpos l]
  have := noncompact_of_points G P
  obtain ⟨b⟩ := Values.exists_big C
  obtain ⟨x, f, h⟩ := exists_infinite_pt b
  obtain ⟨y, -, h'⟩ := 𝓕.exists_pt b
  obtain rfl | n := eq_or_ne x y
  · obtain ⟨ψ, rfl⟩ := exists_profile_mass G p; rw [← h _ (𝓕.mem t), h' T t]
  obtain ⟨T, t, T', t', w, w', d⟩ := 𝓕.exists_pair (w := 4) (w' := 9) (by simp) (by simp)
  have m := 𝓕.mem t; have m' := 𝓕.mem t'
  obtain ⟨ψ, φ, a, c, s⟩ := exists_disjoint_pair G two_pos.le two_pos.le
  obtain ⟨α, β, a', c', -⟩ := exists_disjoint_pair G (a := 2 * 4) (by simp) zero_le_one
  have r := Line.Pt.rk_inf m' (fun g => (f g).trans_ne n) α β
  have box {ψ : Profile G} (e : ψ.mass = 2) := (𝓕.cross t t' d).box (ψ := ψ) zero_le_one zero_le_one (by linarith)
  have z := excess_eq_zero₂.2 ((C.isInfinity.bezout m m' d (by rw [Divisor.sup_eq_add s, Divisor.mass_add]; linarith)).trans (sup_le (box a) (box c)))
  rw [h _ m', h' _ t', a', c'] at r
  rw [s.eq_bot, show (⊥ : Profile G) = 0 from rfl, D_zero_eq m m' d, inf_assoc, inf_of_le_right (kernelAtInfty_le m' _), w,
    excess_inf_sup_eq_mul₂ (T.on_I _) (T.on_K 0) (On.compl (T'.on_I _) d) (On.compl (on_kernelAtInfty m' _) d), excess_of_ge₂ (T.I_le _), excess_eq_rank_sub_rank_inf₂, r, rk_kernelAtInfty m' (by simp), T.rk_I zero_le_one] at z
  norm_num [T.rk_K, w, w', ← mul_sub, T.unit_pos.ne', T'.unit_pos.ne'] at z

variable (m : T ∈ C.frames)
include m

theorem kernelAtInfty_translate (g e) : C.KernelAtInfinity (T.translate g) e = C.KernelAtInfinity T e := by
  obtain ⟨x, -, h⟩ := exists_infinite_pt (Values.exists_big C).some
  obtain ⟨ψ, a⟩ := exists_profile_mass G (le_max_right e 0)
  rw [← kernelAtInfty_max, ← a, ← h _ (C.translate_mem m g), x.K_translate m, h T m, Divisor.mass_translate, a, kernelAtInfty_max]

omit m [C.IsAdditive] in
theorem _root_.Grand.Line.Pt.actual_injective (b : Values.Big C) : Function.Injective (Line.Pt.actual b) := fun x y e =>
  let ⟨T, m, l⟩ := C.unbounded 1; Descent.Separation.eq_of_kernels (T := T) (one_pos.trans_le l) fun ψ => by rw [← Line.Pt.actual_K (b := b) m, e, Line.Pt.actual_K m]

theorem kernelAtInfty_sub (E e) : C.KernelAtInfinity (T.sub E) e = T.K E ⊓ C.KernelAtInfinity T e := by
  obtain ⟨b⟩ := Values.exists_big C
  obtain ⟨x, f, h⟩ := exists_infinite_pt b
  obtain ⟨ψ, a⟩ := exists_profile_mass G (le_max_right e 0)
  rw [← kernelAtInfty_max, ← a, ← h _ (C.sub_mem m E), x.K_sub m, h T m, a, kernelAtInfty_max]
  rintro y - g rfl
  obtain ⟨u, n⟩ := frequently_orbit_iff.1 (Points.unbounded (G := G) (g • y)) {1} isCompact_singleton
  exact n 1 rfl (Line.Pt.actual_injective b (by simp [f]))

theorem rk_K_inf_kernelAtInfty (E) (p : 0 ≤ e) : rk (T.K E ⊓ C.KernelAtInfinity T e) = T.unit * max (T.width - E.mass - e) 0 := kernelAtInfty_sub m E e ▸ rk_kernelAtInfty (C.sub_mem m E) p

theorem K_sup_kernelAtInfty {E : Divisor G P} (p : 0 ≤ e) (l : E.mass + e ≤ T.width) : T.K E ⊔ C.KernelAtInfinity T e = T.K 0 := eq_of_le_of_rk_le (sup_le (T.K_le E) (kernelAtInfty_le m e)) <| by
  have h := rk_sup_add_inf (T.K E) (C.KernelAtInfinity T e); have := E.mass_nonneg
  rw [rk_K_inf_kernelAtInfty m E p, rk_kernelAtInfty m p, T.rk_K, max_eq_left, max_eq_left, max_eq_left] at h <;> linarith [rk_whole T (by linarith)]

theorem rk_D_inf_kernelAtInfty (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) (p : 0 ≤ e) :
    rk (T.D T' ψ ⊓ C.KernelAtInfinity T' e) = T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - e - ψ.mass) 0) :=
  C.lineFamily.rk_D_inf (flagged_mem_lineFamily m) (flagged_mem_lineFamily m') d ψ p

omit m

theorem Ground.nearIso_kernelAtInfty (F : C.Ground) (m : T ∈ F.frames) (m' : T' ∈ F.frames) (w : T'.width = T.width) (E : ι → Divisor G P) (e : ι → ℝ) {δ : ℝ} (p : 0 < δ) :
    NearIso F.const δ (T.K 0) (fun i => T.K (E i) ⊓ C.KernelAtInfinity T (e i)) (T'.K 0) fun i => T'.K (E i) ⊓ C.KernelAtInfinity T' (e i) := by
  obtain ⟨x, -, h⟩ := exists_infinite_pt (Values.exists_big C).some
  choose ψ a using fun i => exists_profile_mass G (le_max_right (e i) 0)
  simpa only [h _ (C.sub_mem m.1 _), h _ (C.sub_mem m'.1 _), a, kernelAtInfty_max, kernelAtInfty_sub m.1, kernelAtInfty_sub m'.1] using x.nearIso F m m' w E ψ p

omit [Complete k] [IsRich k] in
variable (C) in
include C in
theorem exists_disjoint_about {g : G} (n : g ≠ 1) : ∃ ψ : Profile G, ψ.mass = 1 ∧ Disjoint ψ (ψ.about g) := by
  obtain ⟨V, v, h⟩ := exists_nhds_split_inv (compl_singleton_mem_nhds n.symm)
  obtain ⟨α, p, s⟩ := (thin_mass_pos.and (thin_support v)).exists
  refine ⟨α.mass⁻¹ • α, by simp [p.le, p.ne'], Divisor.disjoint_def.2 fun u => by_contra fun z => ?_⟩
  simp only [Divisor.about_group_apply, Divisor.smul_apply, mul_eq_zero, not_or] at z
  exact h _ (s (subset_tsupport _ z.1.2)) _ (s (subset_tsupport _ z.2.2)) (by simp [IsAdditive.comm C g, div_eq_mul_inv])

variable (C) in
include C in
theorem smul_injective (x : P) : Function.Injective fun g : G => g • x := by
  suffices ∀ g : G, g • x = x → g = 1 from fun g h e => inv_mul_eq_one.1 (this _ (by simp [mul_smul, ← show g • x = h • x from e]))
  refine fun g f => by_contra fun n => ?_
  obtain ⟨ψ, a, s⟩ := C.exists_disjoint_about n
  obtain ⟨T, ⟨m, -⟩, T', ⟨m', -⟩, w, w', d⟩ := C.lineFamily.exists_pair two_pos (w' := 8) (by simp)
  have l : T.D T'.toFrame (ψ.about g) ≤ T.D T'.toFrame ψ := le_D_of_lower (o := x) m m' d (T.D_le ..) fun δ p => ((ψ.about g).thin_isBox (P := P) p).mono fun β b u => by
    have := (T.D_le_box T'.toFrame (b (u • x))).trans (sup_le_sup inf_le_left inf_le_right)
    rwa [show (ψ.about g).lower δ = (ψ.lower δ).about g by ext; simp, Divisor.about_about, ← mul_smul, IsAdditive.comm C, mul_smul, f] at this
  have z := rk_mono ((C.isInfinity.bezout m m' d (by norm_num [Divisor.sup_eq_add s, a, w])).trans (sup_le le_rfl l))
  rw [s.eq_bot, show (⊥ : Profile G) = 0 from rfl, rk_D_inf_kernelAtInfty m m' d _ (by simp [w]), IsAdditive.rk_D m m' d, mul_le_mul_iff_right₀ (mul_pos T.unit_pos T'.unit_pos)] at z
  norm_num [w, w', a] at z

end

theorem _root_.Grand.Line.Family.Bezout.isAdditive {𝓕 : Line.Family C} (b : 𝓕.Bezout) (c : ∀ g h : G, g * h = h * g) (z : C.bound = 0) : C.IsAdditive :=
  ⟨c, z, 𝓕.rk_D, b.exists_infinity.imp fun _ => And.left⟩

theorem IsAdditive.transfer_of_mem [C.IsAdditive] {N : SubField k} {x : PPoint N k'} {o : P} {o' : P'} (z : C'.bound = 0) (f : Function.Injective fun g : G => g • o')
    (mem : ∀ T ∈ C.frames, T.Over N o → ∀ e, N (C.KernelAtInfinity T e)) (wide : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∃ U ∈ C'.frames, ValueAt x o o' T U) :
    C'.IsAdditive ∧ ∀ T ∈ C.frames, ∀ U ∈ C'.frames, ValueAt x o o' T U → ∀ e, C'.KernelAtInfinity U e = x (C.KernelAtInfinity T e) := by
  have W (w) (_ : w > 0) : ∃ T ∈ C.lineFamily.set, T.width = w ∧ (∀ e, N (T.I e)) ∧ ∃ U ∈ C'.frames, ValueAt x o o' T.toFrame U :=
    let ⟨T, m, l, _, u, h⟩ := wide w; let ⟨ψ, e⟩ := exists_sub_width T l o
    ⟨_, flagged_mem_lineFamily (C.sub_mem m _), e, mem _ (C.sub_mem m _) (h.sub ψ).mem, _, C'.sub_mem u _, h.sub ψ⟩
  have := (bezout_lineFamily.value ⟨fun h => f (h o')⟩ W).isAdditive (comm C) z
  exact ⟨this, fun T m U u h => (C.lineFamily.value W).kernelAtInfinity_toFrame (T := (lineFlaggedFrame m).value h (mem T m h.mem)) ⟨u, _, flagged_mem_lineFamily m, h, fun e => ⟨mem T m h.mem e, rfl⟩⟩⟩

theorem Ext.transfer [C.IsAdditive] (e : C.Ext C') (z : C'.bound = 0) : C'.IsAdditive ∧ ∀ T ∈ C.frames, ∀ a, C'.KernelAtInfinity (e.frame T) a = e.emb (C.KernelAtInfinity T a) :=
  have o : P := (Points.nonempty G).some
  (IsAdditive.transfer_of_mem z (fun _ _ h => C.smul_injective o (e.injective (by simpa using h))) (fun _ _ _ _ => trivial) fun w =>
    (C.unbounded w).imp fun _ h => ⟨h.1, h.2, _, e.mem h.1, valueAt_ext e h.1 o⟩).imp_right fun h T m => h T m _ (e.mem m) (valueAt_ext e m o)

theorem Ext.isAdditive [C.IsAdditive] (e : C.Ext C') (b : C'.bound = C.bound) : C'.IsAdditive := (e.transfer (b.trans IsAdditive.bound_eq)).1

theorem Ext.kernelAtInfinity_frame_eq_emb [C.IsAdditive] [C'.IsAdditive] (e : C.Ext C') (m : T ∈ C.frames) (a) : C'.KernelAtInfinity (e.frame T) a = e.emb (C.KernelAtInfinity T a) :=
  (e.transfer IsAdditive.bound_eq).2 T m a

instance [C.IsAdditive] : C.full.IsAdditive := (Ext.ofFull C).isAdditive rfl
instance [C.IsAdditive] (j : SitedFieldEmbedding k k') : (C.map j).IsAdditive := (Ext.ofMap C j).isAdditive rfl

theorem kernelAtInfty_full [C.IsAdditive] (m : T ∈ C.frames) (e) : C.full.KernelAtInfinity T e = C.KernelAtInfinity T e := (Ext.ofFull C).kernelAtInfinity_frame_eq_emb m e

end Maass.Curve
