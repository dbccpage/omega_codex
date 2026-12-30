import Gln.GaussianModel.AllRanks.Line.GenusZeroCurves
import Gln.GaussianModel.MaassForms.Descent.Separation.Points
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.MaassForms.Curve.Hom

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Filter Topology Lin.Sub
open Maass.Values (Big)

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P P' ι : Type} [Finite ι] [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {C : Maass.Curve k G P} {C' : Maass.Curve k' G P'} {T T' : Frame k G P} {U U' : Frame k' G P'} {N : SubField k} {o : P} {o' : P'} {ψ φ β : Profile G} {δ : ℝ}

structure ValueAt (x : Maass.PPoint N k') (o : P) (o' : P') (T : Frame k G P) (U : Frame k' G P') : Prop where
  mem : T.Over N o
  width : U.width = T.width
  unit : U.unit = T.unit
  sites : U.sites = T.sites
  K (ψ : Profile G) : U.K (ψ.about o') = x (T.K (ψ.about o))

namespace ValueAt
variable {x : Maass.PPoint N k'} (h : ValueAt x o o' T U)
include h

theorem K_zero : U.K 0 = x (T.K 0) := by simpa using h.K 0
theorem move (g) : ValueAt x o o' (T.move g) (U.move g) := ⟨h.mem.move g, h.width, h.unit, congrArg (g '' ·) h.sites, fun ψ => by simp [h.K, x.map_perm g (h.mem ψ)]⟩
theorem sub (φ : Profile G) : ValueAt x o o' (T.sub (φ.about o)) (U.sub (φ.about o')) :=
  ⟨fun ψ => by simpa [Divisor.about_add] using h.mem (φ + ψ), by simp [h.width], h.unit, h.sites, fun ψ => by simpa [Divisor.about_add] using h.K (φ + ψ)⟩
theorem smul (g : G) : ValueAt x (g • o) (g • o') T U := ⟨h.mem.smul g, h.width, h.unit, h.sites, fun ψ => by simpa [Divisor.about_about] using h.K (ψ.about g)⟩

end ValueAt

theorem valueAt_ext (e : C.Ext C') (m : T ∈ C.frames) (o) : ValueAt (e.emb.toPoint.toPPoint ⊤) o (e.pt o) T (e.frame T) :=
  ⟨fun _ => trivial, e.width_eq m, e.unit_eq m, e.sites_eq m, (e.K_about m · o)⟩

theorem rankExcess_le_rk_mul_sub {S : Set Site} {X Y L M : k.Sub Unit} (x : On S X) (o : On Sᶜ L) (o' : On Sᶜ M) (l : L ≤ M) (h : Y ≤ X ⊔ L) (h' : Y ≤ M) :
    exc Y L ≤ rk X * (rk M - rk L) := by
  grw [le_inf h h', sup_comm, sup_inf_assoc_of_le _ l, excess_sup_le₂, excess_self₃, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right l, (On.indep_compl x o).rk_inf, (On.indep_compl x o').rk_inf]
  linarith

theorem about_sup {x : P} (h : Function.Injective fun g : G => g • x) (ψ φ : Profile G) : (ψ ⊔ φ).about x = ψ.about x ⊔ φ.about x := by
  refine le_antisymm (Divisor.le_def.2 fun y => ?_) (sup_le (Divisor.about_mono le_sup_left x) (Divisor.about_mono le_sup_right x))
  obtain z | p := le_or_gt ((ψ ⊔ φ).about x y) 0
  · exact z.trans (Divisor.nonneg ..)
  obtain ⟨g, -, rfl⟩ := Divisor.about_pos.1 p
  have e (ψ : Profile G) : ψ.about x (g • x) = ψ g := Divisor.about_eq_single fun _ _ e => h e
  simp [e]

theorem tendsto_K_lower (T : Frame k G P) (ψ : Profile G) (o : P) : Tendsto (fun δ => T.K ((ψ.lower δ).about o)) (𝓝[>] 0) (𝓝 (T.K (ψ.about o))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (g := fun δ => T.unit * (ψ.mass - (ψ.lower δ).mass)) (fun _ => dist_nonneg) (fun δ => ?_) ?_)
  · have l : ψ.lower δ ≤ ψ := Divisor.le_def.2 (by simp)
    grw [T.dist_K_about_le]; simp [tsub_eq_zero_of_le l, Divisor.mass_sub l]
  · simpa using ((ψ.tendsto_mass_lower.const_sub ψ.mass).const_mul T.unit).mono_left nhdsWithin_le_nhds

variable [Complete k] [IsRich k]

theorem mem_D (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (h : T.Over N o) (h' : T'.Over N o) (ψ) : N (T.D T' ψ) :=
  N.closed.of_dist fun ε p => by
    obtain ⟨s, near, b⟩ := exists_boxes_orbit m m' d ψ o (half_pos p)
    have z := N.inf h.K_zero h'.K_zero
    refine ⟨boxes T T' s, N.inf z (N.finsetInf fun (A, B) n => ?_), by rw [dist_comm]; linarith⟩
    obtain ⟨b, l⟩ := b _ n
    obtain rfl | a := eq_or_ne A 0
    · rwa [Frame.box, sup_of_le_left (inf_le_inf_left _ (T'.K_le _))]
    obtain ⟨y, a⟩ := DFunLike.ne_iff.1 a
    refine N.sup (N.inf (h.K fun _ n => h.of_orbit (l n)) h'.K_zero) (N.inf h.K_zero (h'.K fun x n => ?_))
    have p := Divisor.apply_pos.2 a; have q := Divisor.apply_pos.2 n
    obtain ⟨g, -, rfl⟩ := Divisor.about_pos.1 ((add_pos p q).trans_le (b _ _ p q))
    simpa using (h'.of_orbit (l a)).smul g⁻¹

theorem le_D_of_lower (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) {Y} (l : Y ≤ T.K 0 ⊓ T'.K 0)
    (h : ∀ δ > 0, ∀ᶠ β in thin G, ∀ g : G, Y ≤ T.K ((ψ.lower δ).about (g • o)) ⊔ T'.K (β.about (g • o))) : Y ≤ T.D T' ψ := by
  refine Curve.le_D_of_far m m' d l fun η p => ?_
  have t := ((ψ.tendsto_mass_lower.const_sub ψ.mass).const_mul (T.unit * T'.unit)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  obtain ⟨δ, s, q⟩ := ((t.eventually (gt_mem_nhds (a := η) (by simpa))).and self_mem_nhdsWithin).exists
  refine ((h δ q).mono fun β h => (Points.unbounded o).mono ?_).frequently
  rintro _ ⟨g, rfl⟩
  have := β.mass_nonneg
  grw [(le_inf (h g) l).trans (T.box_eq T' d _ _).ge, Copying.excess_box_le d (Divisor.about_mono (Divisor.le_def.2 (by simp)) _), ← s]; simp

theorem ValueAt.D_le [Complete k'] [IsRich k'] {x : Maass.PPoint N k'} (h : ValueAt x o o' T U) (h' : ValueAt x o o' T' U') (m : T ∈ C.frames) (m' : T' ∈ C.frames)
    (u : U ∈ C'.frames) (u' : U' ∈ C'.frames) (d : Disjoint T.sites T'.sites) (ψ) : x (T.D T' ψ) ≤ U.D U' ψ := by
  have n := mem_D m m' d h.mem h'.mem ψ
  refine le_D_of_lower (o := o') u u' (by rwa [h.sites, h'.sites]) (le_inf (h.K_zero ▸ x.mono n h.mem.K_zero ((T.D_le T' ψ).trans inf_le_left))
    (h'.K_zero ▸ x.mono n h'.mem.K_zero ((T.D_le T' ψ).trans inf_le_right))) fun δ p => (ψ.thin_isBox (P := P) p).mono fun β b g => ?_
  have a := h.mem.smul g (ψ.lower δ); have a' := h'.mem.smul g β
  rw [(h.smul g).K, (h'.smul g).K, ← x.map_sup_of_indep a a' (On.indep (T.on_K _) (T'.on_K _) d)]
  exact x.mono n (N.sup a a') ((T.D_le_box T' (b _)).trans (sup_le_sup inf_le_left inf_le_right))

omit [Complete k] [IsRich k] in
theorem ext_frame_K [Complete k'] [IsRich k'] (e : C.Ext C') (m : T ∈ C.frames) (u : U ∈ C'.frames) (o : P)
    (h : ∀ ψ : Profile G, U.K (ψ.about (e.pt o)) = e.emb (T.K (ψ.about o))) : (e.frame T).K = U.K :=
  Curve.K_eq_of_orbit (e.mem m) u fun ψ => (e.K_about m ψ o).trans (h ψ).symm

section
variable {v : C.Var} {σ : PartialFieldEmb v.const k'} {p q : Maass.PPoint v.field k'}

theorem moves_inv {g : G} (h : v.Moves g p q) : v.Moves g⁻¹ q p := fun ι _ A a => by rw [h ι _ (v.field_tr _ a), v.tr_tr _ _ a, inv_mul_cancel, v.tr_one a]

omit [Complete k] [IsRich k] in
theorem point_K_le (x : p.Extends σ) (m : T ∈ v.frames) (ψ : Profile G) : p (T.K (ψ.about v.pt)) ≤ σ (T.K 0) :=
  x.eq m.2.K_zero ▸ p.mono (v.field_K m ψ) (v.const_le m.2.K_zero) (T.K_le _)

theorem rk_inf_two (x : p.Extends σ) (y : q.Extends σ) (h : ∀ g, ¬v.Moves g p q) (m : T ∈ v.frames) (ψ φ : Profile G) :
    rk (p (T.K (ψ.about v.pt)) ⊓ q (T.K (φ.about v.pt))) = T.unit * max (T.width - ψ.mass - φ.mass) 0 := by
  have := v.rk_inf_K (σ := σ) m (y := fun b : Bool => cond b p q) (by simp [x, y]) (ψ := (cond · ψ φ)) <| by
    rintro (_ | _) (_ | _) n _ _ _ _ s <;> first | exact n rfl | exact h _ s | exact h _ (moves_inv s)
  rw [sub_sub, ← inf_of_le_right (point_K_le x m ψ), inf_assoc]; simpa using this

theorem point_box (x : p.Extends σ) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (b : IsBox ψ (φ.about v.pt) (β.about v.pt)) :
    σ (T.D T' ψ) ≤ p (T.K (φ.about v.pt)) ⊔ p (T'.K (β.about v.pt)) := by
  have c := Curve.Ground.const_D m m' d ψ
  rw [← x.eq c, ← p.map_sup_of_indep (v.field_K m φ) (v.field_K m' β) (On.indep (T.on_K _) (T'.on_K _) d)]
  exact p.mono (v.const_le c) (v.field.sup (v.field_K m φ) (v.field_K m' β)) ((T.D_le_box T' b).trans (sup_le_sup inf_le_left inf_le_right))

end

variable (b : Big C)

def back : PartialFieldEmb b.u.const k := b.e.emb.invOn.restrict b.const_eq.le

omit [IsRich k] in
@[simp] theorem back_emb (X : k.Sub ι) : back b (b.e.emb X) = X := (b.e.emb.toPartialFieldEmb ⊤).symm_apply_apply (X := X) trivial

omit [IsRich k] in
theorem emb_back {Y : b.Ω'.Sub ι} (c : b.u.const Y) : b.e.emb (back b Y) = Y := by obtain ⟨X, -, rfl⟩ := b.const_eq.le c; exact congrArg _ (back_emb b X)

theorem le_rk_of_boxes (m : T ∈ C.frames) {X : k.Sub Unit} (o : On T.sites X) (p : 0 < δ) (h : ∀ w, ∃ T' ∈ C.frames, w ≤ T'.width ∧ Disjoint T.sites T'.sites ∧
    ∃ L ≤ T'.K 0, On T'.sites L ∧ rk L = T'.unit * max (T'.width - δ) 0 ∧ T.D T' ψ ≤ X ⊔ L) : T.unit * max (T.width - ψ.mass) 0 ≤ rk X := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨b⟩ := Values.exists_big C
  obtain ⟨w, f⟩ := b.u.fill (b.u.subbundle_kernel (b.mem m) ψ) δ (mul_pos e p)
  obtain ⟨T', m', l, d, L, le, s, r, box⟩ := h (max w δ)
  obtain ⟨l, l'⟩ := max_le_iff.1 l
  replace r : rk (T'.K 0) - rk L = δ * T'.unit := by rw [r, rk_whole T' (p.le.trans l'), max_eq_left (by linarith)]; ring
  have f := f _ (b.mem m') (b.e.width_eq m' ▸ l) (On.compl (Frame.on_K ..) (by rw [b.e.sites_eq m, b.e.sites_eq m']; exact d.symm)) (back b) L
  rw [← b.D_eq m m' d, b.e.K_zero m', back_emb, back_emb, b.e.emb.rk_eq, r, b.e.unit_eq m', b.e.sites_eq m', Frame.rk_K, b.e.unit_eq m, b.e.width_eq m,
    Divisor.mass_about, Lin.Sub.pow_unit] at f
  have := (f le s le_rfl).trans (r ▸ rankExcess_le_rk_mul_sub o (On.compl s d) (On.compl (T'.on_K 0) d) le box ((T.D_le ..).trans inf_le_right))
  exact le_of_mul_le_mul_left (by linarith) (mul_pos p T'.unit_pos)

structure Pt where
  val : Point b.Ω' k
  val_emb {ι : Type} [Finite ι] (X : k.Sub ι) : val (b.e.emb X) = X

attribute [simp] Pt.val_emb

namespace Pt
variable {b} (x y : Pt b)

@[ext] theorem ext {x y : Pt b} (h : ∀ (ι : Type) [Finite ι] (Y : b.Ω'.Sub ι), x.val Y = y.val Y) : x = y := by cases x; cases y; congr; exact Point.ext h

abbrev point : Maass.PPoint b.u.field k := x.val.toPPoint _

theorem «extends» : x.point.Extends (back b) := ⟨b.u.const_le, fun c => (congrArg (x.val ·) (emb_back b c).symm).trans (x.val_emb _)⟩

def comp (p : Maass.PPoint b.u.field b.Ω') (f : p.Fixes b.u.const) : Pt b := ⟨x.val.comp (p.after (.id _) fun _ _ => b.field), 
  fun X => (congrArg (x.val ·) (f.eq (b.const X))).trans (x.val_emb X)⟩

@[simp] theorem comp_val (p f) (Y : b.Ω'.Sub ι) : (x.comp p f).val Y = x.val (p Y) := rfl

def of (p : Maass.PPoint b.u.field b.Ω') (f : p.Fixes b.u.const) (c : ∀ (ι : Type) [Finite ι] (Y : b.Ω'.Sub ι), b.u.field Y → b.u.const (p Y)) : Pt b :=
  ⟨((back b).toPPoint.comp p c).after (.id _) fun _ _ => b.field, fun X => (congrArg (back b ·) (f.eq (b.const X))).trans (back_emb b X)⟩

@[simp] theorem of_val (p f c) (Y : b.Ω'.Sub ι) : (of p f c).val Y = back b (p Y) := rfl

instance instSMulCarrier : SMul G (Pt b) := ⟨fun g x => x.comp _ (b.u.fixes (g • b.u.pt))⟩

theorem smul_val (g : G) (Y : b.Ω'.Sub ι) : (g • x).val Y = x.val (b.u.tr g Y) := rfl

instance instMulActionCarrier : MulAction G (Pt b) where
  one_smul x := ext fun _ _ Y => by rw [smul_val, b.u.tr_one (b.field Y)]
  mul_smul g h x := ext fun _ _ Y => by simp only [smul_val, b.u.tr_tr _ _ (b.field Y)]

variable (b) in
def actual : P →[G] Pt b := ⟨fun y => of _ (b.u.fixes (b.e.pt y)) fun _ _ _ => b.u.const_val (b.rational y),
  fun g y => ext fun _ _ Y => by simp [smul_val, b.u.val_tr _ _ (b.field Y)]⟩

theorem emb_actual (y) (Y : b.Ω'.Sub ι) : b.e.emb ((actual b y).val Y) = b.u.val (b.e.pt y) Y := emb_back b (b.u.const_val (b.rational y) (b.field Y))

variable {x y} in
theorem smul_eq {g : G} (h : b.u.Moves g x.point y.point) : g • x = y := ext fun ι _ Y => (h ι Y (b.field Y)).symm

def K (T : Frame k G P) (ψ : Profile G) : k.Sub Unit := x.val ((b.e.frame T).K (ψ.about b.u.pt))

variable (m : T ∈ C.frames)
include m

theorem K_zero : x.K T 0 = T.K 0 := by simp [K, b.e.K_zero m]
omit m in theorem K_anti : Antitone (x.K T) := fun _ _ l => x.val.mono (Frame.K_anti _ (Divisor.about_mono l _))
theorem K_le (ψ) : x.K T ψ ≤ T.K 0 := (x.K_anti zero_le).trans (x.K_zero m).le
theorem on_K (ψ) : On T.sites (x.K T ψ) := x.val.on (b.e.sites_eq m ▸ Frame.on_K ..)
theorem rk_K (ψ : Profile G) : rk (x.K T ψ) = T.unit * max (T.width - ψ.mass) 0 := by simp [K, Frame.rk_K, b.e.unit_eq m, b.e.width_eq m]
theorem smul_K (g : G) (ψ : Profile G) : (g • x).K T ψ = x.K T (ψ.about g) := by simp [K, smul_val, b.u.tr_apply, b.u.val_K _ (b.mem m), Divisor.about_about]

theorem actual_K (y) (ψ : Profile G) : (actual b y).K T ψ = T.K (ψ.about y) := b.e.emb.eq_iff.1 (by rw [K, emb_actual, b.u.val_K _ (b.mem m), b.e.K_about m])

theorem K_move (g ψ) : x.K (T.move g) ψ = perm g (x.K T ψ) := by
  rw [K, ext_frame_K b.e (C.move_mem m g) (b.C'.move_mem (b.e.mem m) g) (Points.nonempty G).some (by simp [b.e.K_about m])]; exact x.val.map_perm ..

theorem K_translate (g ψ) : x.K (T.translate g) ψ = x.K T (g • ψ) := by
  rw [K, ext_frame_K b.e (C.translate_mem m g) (b.C'.translate_mem (b.e.mem m) g) (Points.nonempty G).some (by simp [Divisor.translate_about, b.e.K_about m])]
  simp [K, Divisor.translate_about]

theorem K_sub_eq (E) (ψ : Profile G) : x.K (T.sub E) ψ = x.val ((b.e.frame T).K (E.push b.e.pt b.e.injective + ψ.about b.u.pt)) := by
  rw [K, ext_frame_K b.e (C.sub_mem m E) (b.C'.sub_mem (b.e.mem m) (E.push b.e.pt b.e.injective)) (Points.nonempty G).some (by simp [← b.e.K_push m])]; rfl

variable {x y} in
theorem eq_of_K (p : 0 < T.width) (h : ∀ ψ, x.K T ψ = y.K T ψ) : x = y :=
  ext fun _ _ Y => b.u.eq_of_K (b.mem m) (b.e.width_eq m ▸ p) x.extends y.extends h (b.field Y)

variable {x y} in
theorem rk_inf (h : ∀ g : G, g • x ≠ y) (ψ φ : Profile G) : rk (x.K T ψ ⊓ y.K T φ) = T.unit * max (T.width - ψ.mass - φ.mass) 0 := by
  rw [← b.e.unit_eq m, ← b.e.width_eq m]; exact rk_inf_two x.extends y.extends (fun g s => h g (smul_eq s)) (b.mem m) ψ φ

theorem K_sub {E : Divisor G P} (h : ∀ y, 0 < E y → ∀ g : G, g • actual b y ≠ x) (ψ) : x.K (T.sub E) ψ = T.K E ⊓ x.K T ψ := by
  have one {T} (m : T ∈ C.frames) (φ : Profile G) {y} (p : 0 < E y) : x.K (T.sub (φ.about y)) ψ = T.K (φ.about y) ⊓ x.K T ψ := by
    refine eq_of_le_of_rk_le ?_ (by rw [← actual_K (b := b) m, rk_inf m (h y p), x.rk_K (C.sub_mem m _)]; simp)
    rw [x.K_sub_eq m, ← x.val_emb (T.K _), ← b.e.K_push m]
    exact le_inf (x.val.mono (Frame.K_anti _ le_self_add)) (x.val.mono (Frame.K_anti _ le_add_self))
  obtain ⟨n, α, y, p, e⟩ := E.exists_cells univ_mem
  rw [← e]
  induction (.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simpa [x.K_sub_eq m, K] using x.K_le m ψ
  | cons a s _ ih =>
    rw [Finset.sum_cons, add_comm, ← Frame.sub_sub, one (C.sub_mem m _) _ (p a).2, ih, ← inf_assoc]
    exact congrArg (· ⊓ _) (inf_of_le_left (T.K_anti le_self_add))

theorem rk_D_inf (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ φ : Profile G) (y : P) : rk (T.D T' ψ ⊓ x.K T' φ) = rk (T.D (T'.sub (φ.about y)) ψ) := by
  have e (x : Pt b) := b.u.excess_sections_point_eq (b.mem m') (Values.dom_K b.u (b.mem m) (by rwa [b.e.sites_eq m, b.e.sites_eq m']) ψ) x.extends φ
  simp only [← b.D_eq m m' d, back_emb, Lin.Sub.pow_unit] at e
  have : exc _ (x.K T' φ) = exc _ ((actual b y).K T' φ) := (e x).trans (e (actual b y)).symm
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_right_inj, actual_K m'] at this
  have s := Curve.D_sub m m' d 0 (φ.about y) ψ
  rw [Frame.sub_zero, ← inf_assoc, inf_of_le_left ((T.D_le T' ψ).trans inf_le_left)] at s
  rw [this, s]

omit m in
theorem nearIso (F : C.Ground) (m : T ∈ F.frames) (m' : T' ∈ F.frames) (w : T'.width = T.width) (E : ι → Divisor G P) (ψ : ι → Profile G) (p : 0 < δ) :
    NearIso F.const δ (T.K 0) (fun i => x.K (T.sub (E i)) (ψ i)) (T'.K 0) fun i => x.K (T'.sub (E i)) (ψ i) := fun R c => by
  set A := fun i => (E i).push b.e.pt b.e.injective + (ψ i).about b.u.pt
  obtain ⟨_, _, _, ⟨Q, q, rfl⟩, ⟨Q', q', rfl⟩, ⟨Θ, θ, rfl⟩, o, o', n, n', iso, near⟩ := (b.e.ground F).nearIso (b.e.frame_mem m) (b.e.frame_mem m')
    (by rw [b.e.width_eq m.1, b.e.width_eq m'.1, w]) (Set.finite_range A) p _ (c.union (T.countable.union T'.countable))
  change On _ (b.e.emb Q) at o; change On _ (b.e.emb Q') at o'
  change GraphIso (b.e.emb Θ) ⊥ (_ ⊓ b.e.emb Q) ⊥ (_ ⊓ b.e.emb Q') at iso
  have s := x.val.on o; have s' := x.val.on o'
  rw [x.val_emb] at s s'
  refine ⟨Q, Q', Θ, q, q', θ, by sites, by sites, by rintro rfl; simp at n, by rintro rfl; simp at n', ?_, fun i => ?_⟩
  · rw [b.e.K_zero m.1, b.e.K_zero m'.1] at iso
    constructor <;> apply b.e.emb.eq_iff.1 <;> simp [iso.source, iso.kernel, iso.target, iso.slack]
  have e {T} (m : T ∈ C.frames) {Q : k.Sub Unit} (o : On T.sitesᶜ (b.e.emb Q)) : x.K (T.sub (E i)) (ψ i) ⊓ Q = x.val ((b.e.frame T).K (A i) ⊓ b.e.emb Q) := by
    rw [x.val.map_inf_of_indep (On.indep_compl (b.e.sites_eq m ▸ Frame.on_K ..) o), x.K_sub_eq m, x.val_emb]
  have l := inf_le_inf_right (b.e.emb Q) ((b.e.frame T).K_le (A i))
  have t : x.val ((b.e.emb Θ).relImage ((b.e.frame T).K (A i) ⊓ b.e.emb Q)) = Θ.relImage (x.K (T.sub (E i)) (ψ i) ⊓ Q) := by
    refine x.val.eq_of_ge (by simpa [e m.1 (Q := Q) (by sites)] using x.extends.relImage_le (b.const Θ) (b.field _) (l.trans iso.source.ge)) ?_
    have l' : b.e.emb (x.K (T.sub (E i)) (ψ i) ⊓ Q) ≤ (b.e.frame T).K 0 ⊓ b.e.emb Q := by
      rw [b.e.K_zero m.1, ← b.e.emb.map_inf]; exact b.e.emb.mono (inf_le_inf_right _ ((x.K_le (C.sub_mem m.1 _) _).trans (T.K_le _)))
    rw [← b.e.emb.rk_eq (Θ.relImage _), b.e.emb.map_relImage, iso.rk_relImage, iso.rk_relImage, inf_of_le_left l, inf_of_le_left l', e m.1 (by sites)]; simp
  rw [← t, e m'.1 (by sites), ← b.e.emb.rk_eq, b.e.emb.map_inf, ← b.e.K_zero m.1]
  exact (x.val.dist_le ..).trans (near ⟨_, i, rfl⟩)

end Pt
end Grand.Line
