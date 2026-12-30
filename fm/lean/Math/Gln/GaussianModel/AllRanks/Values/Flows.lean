import Gln.GaussianModel.AllRanks.Values.Profiles
import Gln.GaussianModel.AllRanks.Units.Powers

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology HaarGroup
open Base (View)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {ι : Type} [Finite ι] {I : Type} {c w t s δ ε : ℝ} {L : Filter I}

section
variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {φ : Base.Flow v} {T U : Frame Ω G P} {ψ : Profile G}
  {l : Filter (Frame Ω G P)}

theorem exists_target [NoncompactSpace G] [C.IsLine] {𝓢 : Set (Profile G)} (a : Ample 𝓢) (le : ψ.mass ≤ w) :
    ∃ b, ∀ T ∈ v.frames, T.width = w → TargetLe v (T.K (ψ.about v.pt)) b := by
  obtain ⟨γ, mass⟩ := exists_profile_mass (G := G) (sub_nonneg.2 le)
  obtain ⟨σ, -, -, big⟩ := a.exists_ideal C v.base (γ := ψ) (ψ := γ) isOpen_univ (Set.subset_univ _)
  refine ⟨σ.mass, fun T m width => ⟨v.subbundle_kernel m ψ, fun X x l => ?_⟩⟩
  obtain ⟨R, cR, o⟩ := exists_on X
  obtain ⟨U, u, wU, d⟩ := v.exists_frame (σ.mass + ψ.mass) (T.countable.union cR)
  have dis : Disjoint U.sites T.sites := by sites
  have rat := v.rational_base.div γ
  have dX : v.dom U X := ⟨x.1, by sites⟩
  have dB : v.dom U (T.K (ψ.about v.pt)) := ⟨v.field_K m ψ, On.compl (T.on_K _) dis⟩
  have dK : v.dom U (T.K (γ.about v.base)) := ⟨v.const_le (v.const_K m rat), On.compl (T.on_K _) dis⟩
  obtain ⟨N, n, oN, i⟩ := v.rich.exists_isCompl_off (le_baseConstantPart (v.const_K_zero m)) U.countable (On.compl (T.on_K _) dis)
  have dN : v.dom U (T.K (γ.about v.base) ⊔ N) := (v.dom U).sup dK ⟨v.const_le n, oN⟩
  have k : U.K (σ.about v.base) ≤ (T.K (γ.about v.base) ⊔ N) ⊔ v.Γ U (T.K (ψ.about v.pt)) := by
    have a := Curve.K_le_sup_D m.1 u.1 dis.symm (by simp [mass, width]) (by simp [wU]) big
    have b := sup_inf_pow (X := T.K 0) (X' := N) (Q := U.K (σ.about v.base)) (by sites [T.on_K 0, U.on_K (σ.about v.base)]) (by sites [U.on_K (σ.about v.base)])
    rw [i.sup_eq_top, pow_unit] at b
    rw [v.Γ_K u m dis]; order
  have r := rk_sup_add_inf (v.Γ U X ⊓ U.K (σ.about v.base)) (v.Γ U (T.K (ψ.about v.pt)))
  have sub : v.Γ U X ⊓ U.K (σ.about v.base) ⊔ v.Γ U (T.K (ψ.about v.pt)) ≤ v.Γ U (X ⊓ (T.K (γ.about v.base) ⊔ N)) ⊔ v.Γ U (T.K (ψ.about v.pt)) := by
    have a := inf_sup_assoc_of_le (T.K (γ.about v.base) ⊔ N) (v.Γ_mono U l)
    have b := v.Γ_le U X
    rw [v.Γ_inf u dX dN, v.Γ_const u (v.const.sup (v.const_K m rat) n) dN.2]; order
  have a := (rk_mono sub).trans (rk_sup_le ..)
  have e := v.rk_Γ_inf u dX (σ.about v.base)
  have e' : rk (v.Γ U (T.K (ψ.about v.pt)) ⊓ U.K (σ.about v.base)) = 0 := by rw [v.Γ_K u m dis, Frame.D_inf_K dis.symm (by simp [wU]), rk_bot]
  simp only [pow_unit, wU, Divisor.mass_about, add_sub_cancel_left] at e
  rw [v.rk_Γ u ((v.dom U).inf dX dN)] at a
  have h0 := le_of_mul_le_mul_left (by linarith [rk_mono (by order : v.Γ U X ⊓ U.K (σ.about v.base) ⊓ v.Γ U (T.K (ψ.about v.pt)) ≤
    v.Γ U (T.K (ψ.about v.pt)) ⊓ U.K (σ.about v.base))] : U.unit * v.h0 X ψ.mass ≤ U.unit * v.h0 (X ⊓ (T.K (γ.about v.base) ⊔ N)) U.width) U.unit_pos
  have z : Disjoint (T.K (ψ.about v.pt)) (T.K (γ.about v.base) ⊔ N) := Disjoint.disjoint_sup_right_of_disjoint_sup_left
    (disjoint_iff.2 (rk_eq_zero.1 (by simp [← T.K_add (v.disjoint_about rat ψ), T.rk_K, mass, width, -rk_eq_zero]))) (i.disjoint.mono_left (sup_le (T.K_le _) (T.K_le _)))
  have small : rk (X ⊓ (T.K (γ.about v.base) ⊔ N)) ≤ rk X - rk (T.K (ψ.about v.pt)) := by
    have := rk_sup_add_inf (T.K (ψ.about v.pt)) (X ⊓ (T.K (γ.about v.base) ⊔ N))
    rw [(z.mono_right inf_le_right).eq_bot, rk_bot] at this
    linarith [rk_mono (sup_le l (inf_le_left (b := T.K (γ.about v.base) ⊔ N)))]
  have w0 : 0 ≤ U.width := wU ▸ add_nonneg σ.mass_nonneg ψ.mass_nonneg
  grw [v.h0_le_add (v.field.inf x.1 dN.1) w0, v.h0_of_nonpos _ le_rfl, sub_zero, small, wU] at h0
  rw [v.ht_K m]
  rw [T.rk_K, Divisor.mass_about] at h0 ⊢
  linarith [v.le_ht x ψ.mass]

variable (φ l) in
structure Rational : Prop where
  full : C.IsFull
  pointed : φ.Pointed
  frame : ∀ {t} (p : 0 < t) {T}, T ∈ v.frames → ∃ U ∈ v.frames, (Level.ofEquiv (.refl G) t p).Maps (φ.emb t ·) T v.pt U v.pt
  neBot : l.NeBot
  fresh : l ≤ Base.fresh v

structure Flows (φ : Base.Flow v) (t : ℝ) (T U : Frame Ω G P) : Prop where
  mem : U ∈ v.frames
  width : U.width = t * T.width
  sites : U.sites = T.sites
  K (ψ : Profile G) : φ.emb t (T.K (ψ.about v.pt)) = U.K ((t • ψ).about v.pt)

def flow (φ : Base.Flow v) (t : ℝ) (T : Frame Ω G P) : Frame Ω G P := @Classical.epsilon _ ⟨T⟩ (Flows φ t T)

theorem Rational.flows (r : Rational φ l) (p : 0 < t) (m : T ∈ v.frames) : Flows φ t T (flow φ t T) := Classical.epsilon_spec <| by
  obtain ⟨U, u, k⟩ := r.frame p m
  have o (E) : On T.sites (U.K E) := ⟨_, subset_rfl, T.countable, fun g fix => congrFun (Curve.K_eq_of_orbit (x := v.pt) (C.move_mem u.1 g) u.1 fun ψ => by
    obtain ⟨ψ, rfl⟩ := Level.surjective_ofEquiv (.refl G) t p ψ
    rw [Frame.move_K, ← k.K]; exact On.fixed ((φ.emb t).toPPoint.on (v.field_K m ψ) (T.on_K _)) fix) E⟩
  exact ⟨{ U with sites := T.sites, countable := T.countable, on_K := o }, ⟨r.full U u.1 _ ((Frame.IsCopy.refl U).relabel id rfl rfl (fun _ => rfl) fun _ => rfl), u.2⟩,
    k.width.trans (by rw [Level.scale_ofEquiv _ _ _ (.id _)]), rfl, fun ψ => Base.profile_eq_smul p ψ ▸ k.K ψ⟩

theorem Rational.full_flow (r : Rational φ l) (p : 0 < w) : ∀ᶠ T in l.map (flow φ w), T ∈ v.frames ∧ Full C w T :=
  eventually_map.2 <| (Base.fresh_frame.filter_mono r.fresh).mono fun T ⟨m, e, top⟩ =>
    have f := r.flows p m; ⟨f.mem, f.mem.1, by simp [f.width, e], by simpa [top, eq_comm, show w • (0 : Profile G) = 0 by ext; simp] using f.K 0⟩

theorem takes_K {h : View φ} {p : 0 < t} {U} (k : h.Takes p T U) (ψ : Profile G) : h.hom.emb (φ.emb t (T.K (ψ.about v.pt))) = U.K ((t • ψ).about h.var.pt) :=
  Base.profile_eq_smul p ψ ▸ k.maps.K ψ

theorem takes_width {h : View φ} {p : 0 < t} {U} (k : h.Takes p T U) : U.width = t * T.width := k.maps.width.trans (by rw [Level.scale_ofEquiv _ _ _ (.id _)])

theorem Rational.off (r : Rational φ l) (p : 0 < w) {R : Set Site} (c : R.Countable) : ∀ᶠ T in l.map (flow φ w), Disjoint R T.sites :=
  eventually_map.2 <| ((Base.fresh_frame.and (Base.fresh_disjoint c)).filter_mono r.fresh).mono fun _ m => (r.flows p m.1.1).sites ▸ m.2.symm

theorem Rational.isBase (r : Rational φ l) {h : View φ} (b : h.IsBase c l id) (q : 0 < w) (p : 0 < t) (A : Ω.Sub ι) :
    ∃ U, IsBase h.height c (t * w) (l.map (flow φ w)) U ∧ ∀ T ∈ v.frames, On T.sitesᶜ A → h.Takes p T (U T) ∧ On (U T).sitesᶜ A := by
  have : Nonempty (Frame h.field G h.Pt) := ⟨(h.var.wide 0).choose⟩
  choose! U k using fun T => h.exists_takes_off (A := A) p (T := T)
  have := b (mul_pos p q) (T' := fun T => U (flow φ w T)) <| ((Base.fresh_frame.and (Base.fresh_off A)).filter_mono r.fresh).mono fun T ⟨⟨m, _⟩, o⟩ => by
    have f := r.flows q m
    have k := (k _ f.mem (f.sites ▸ o)).1
    refine ⟨k.mem, by rw [takes_width k, f.width, Level.scale_ofEquiv _ _ _ (.id _), mul_assoc, id], fun ψ => ?_⟩
    rw [Base.profile_eq_smul, id, φ.emb_mul p q (v.field_K m ψ), f.K, takes_K k]
    congr 2; ext; simp [p.le, q.le, (mul_pos p q).le, mul_assoc]
  exact ⟨U, ⟨this.pos, this.one_le, this.frame, this.tilt⟩, k⟩

theorem takes_base {h : View φ} {p : 0 < t} {U} (k : h.Takes p T U) (f : φ.Pointed) (z : h.hom.Takes v.base h.var.base) (m : T ∈ v.frames) (ψ : Profile G) :
    h.hom.emb (φ.emb t (T.K (ψ.about v.base))) = U.K ((t • ψ).about h.var.base) := by
  rw [← h.var.val_K _ k.mem, ← takes_K k, ← v.val_K _ m]
  exact .symm ((z.val_eq _ ((φ.hom p).field (v.field_K m ψ))).trans (congrArg _ ((f p).val_eq _ (v.field_K m ψ))))

variable (ι) in
theorem Rational.size_Γ (r : Rational φ l) {h : View φ} (b : h.IsBase c l id) (q : 0 < w) (a s : ℝ) : ∃ z, ∀ δ > 0, ∀ᶠ η in 𝓝 0, ∀ B : Ω.Sub ι,
    TargetLe v B a → h.height.Size (h.hom.emb B) s η → ∀ᶠ T in l.map (flow φ w), HasSize (h.rationalConstantsEmbedding (v.Γ T B)) z δ := by
  refine ⟨4 * c * max 1 (a / w) * max s (1 * w * Nat.card ι) + 1, fun δ p => ?_⟩
  filter_upwards [((continuous_const_mul (2 * c * max 1 (a / w))).tendsto' 0 0 (by simp)).eventually_le_const (half_pos p)] with η le B target z
  obtain ⟨U, b, k⟩ := r.isBase b q one_pos B
  obtain ⟨R, cR, o⟩ := exists_on B
  have f := target.bdl.1
  filter_upwards [r.full_flow q, r.off q cR, b.size (.shifts (target.hom h.hom).bdl) (le_max_left 1 (a / w)) (max s (1 * w * Nat.card ι)) η
    (lt_min one_pos (half_pos p))] with T m d H
  replace o := On.compl o d.symm
  obtain ⟨k, o'⟩ := k T m.1 o
  rw [h.toWorld_eq_height_emb_hom_emb, ← h.hom.Γ_eq m.1 k.mem ⟨k.maps.width, fun ψ => (congrArg _ (φ.emb_one (v.field_K m.1 ψ))).symm.trans (k.maps.K ψ)⟩ ⟨f, o⟩ o']
  exact (H _ (mem_shifts _) (h.hom.emb.toPPoint.on f o') ((target.hom h.hom).mono (by simp [← div_le_iff₀ q])) (le_max_right ..) (z.mono (le_max_left ..) le_rfl)).mono
    (by simp) (by linarith [min_le_right 1 (δ / 2)])

theorem size_of_one {h : View φ} {B : Ω.Sub ι} (f : v.field B) (z : h.height.Size (h.hom.emb (φ.emb 1 B)) s δ) : h.height.Size (h.hom.emb B) s δ := by
  rwa [φ.emb_one f] at z

@[reducible] def _root_.Grand.Base.View.toHeight (h : View φ) : Height φ.neutral v.const := { L := h.L, emb := h.rationalConstantsEmbedding, le := φ.le_const, neutral := h.neutral }

end

variable {n : ℕ} [NeZero n] {P β : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P} {v : C.Var} {φ : Base.Flow v}
  {ψ : Profile (FarGroup n)} {l : Filter (Frame Ω (FarGroup n) P)} (r : Rational φ l)
include r

theorem Rational.size_K {h : Lens φ} (b : h.IsBase c l id) (q : 0 < w) (m : ψ ∈ smooth n) : ∃ s ≥ 0, ∀ t > 0, ∀ δ > 0, ∀ᶠ T in l.map (flow φ w),
    HasSize (h.height.emb (h.hom.emb (φ.emb t (T.K (ψ.about v.base))))) (t * s) δ ∧ h.height.Size (h.hom.emb (φ.emb t (T.K (ψ.about v.pt)))) (t * s) δ := by
  obtain ⟨ψ', s, d, H⟩ := h.thetas.smooth m
  obtain ⟨k, -, gen⟩ := h.thetas.shifts.size_generic
  obtain ⟨z, z0, l₁, l₂⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (6 * c * (s + w))).and (eventually_ge_atTop (6 * c * (k * s + w))))).exists
  refine ⟨z, z0, fun t p δ e => ?_⟩
  obtain ⟨U, b, takes⟩ := r.isBase b q p (⊤ : Ω.Sub Unit)
  obtain ⟨F, div, size⟩ := H t p
  have j := Jets.disjoint_of_free h.free (Jets.disjoint_smul d t)
  filter_upwards [r.full_flow q, b.size_K j div size e, gen b j div size e] with T m x y
  have k := (takes T m.1 (by simp)).1
  rw [takes_K k, takes_base k r.pointed h.takes m.1]
  exact ⟨x.mono (by grw [← l₁]; linarith) le_rfl, y.mono (by grw [← l₂]; linarith) le_rfl⟩

variable [Finite β] {h : β → Lens φ} {c : β → ℝ} (b : ∀ i, (h i).IsBase (c i) l id)
include b

theorem Rational.fine_K (p : 0 < w) (m : ψ ∈ smooth n) : Fine (l.map (flow φ w)) (fun i => (h i).toHeight) fun T => T.K (ψ.about v.base) := by
  refine fine_of_forall ((r.full_flow p).mono fun _ m => m.1.2 ψ) fun i => ?_
  obtain ⟨s, -, k⟩ := r.size_K (b i) p m
  exact ⟨1 * s, fun δ q => (k 1 one_pos δ q).mp ((r.full_flow p).mono fun _ m k => by
    rw [φ.emb_one (v.const_le (m.1.2 ψ)), ← (h i).toWorld_eq_height_emb_hom_emb] at k; exact k.1)⟩

theorem Rational.fine_D [C.IsLine] {w' : ℝ} (p : 0 < w) (p' : 0 < w') (m : ψ ∈ smooth n) (le : ψ.mass ≤ w) :
    Fine ((l.map (flow φ w)).curry (l.map (flow φ w'))) (fun i => (h i).toHeight) fun T => T.1.D T.2 ψ := by
  have e : ∀ᶠ T in (l.map (flow φ w)).curry (l.map (flow φ w')), v.Γ T.2 (T.1.K (ψ.about v.pt)) = T.1.D T.2 ψ := by
    simp only [eventually_curry_iff]
    exact (r.full_flow p).mono fun T m => ((r.full_flow p').and (r.off p' T.countable)).mono fun T' m' => v.Γ_K m'.1.1 m.1 m'.2.symm ψ
  refine fine_of_forall (e.mono fun _ e => by rw [← e]; exact v.const_Γ ..) fun i => ?_
  obtain ⟨s, -, k⟩ := r.size_K (b i) p m
  obtain ⟨a, target⟩ := exists_target (v := v) ample_smooth le
  obtain ⟨z, H⟩ := r.size_Γ Unit (b i) p' a (1 * s)
  refine ⟨z, fun δ q => Eventually.mp (p := fun T => HasSize ((h i).rationalConstantsEmbedding (v.Γ T.2 (T.1.K (ψ.about v.pt)))) z δ) ?_ (e.mono fun _ e H => by rw [e] at H; exact H)⟩
  obtain ⟨η, q, H⟩ := (H δ q).exists_gt
  simp only [eventually_curry_iff]
  exact (k 1 one_pos η q).mp ((r.full_flow p).mono fun T m k => H _ (target T m.1 m.2.width) (size_of_one (v.field_K m.1 ψ) k.2))

theorem Rational.bases [C.IsLine] : Bases (fun i => (h i).toHeight) C v.base (smooth n) fun w => l.map (flow φ w) :=
  ⟨ample_smooth, fun _ => r.neBot.map _, fun p => (r.full_flow p).mono fun _ => And.right, fun p => r.off p, r.fine_K b, r.fine_D b⟩

end Grand.Value
