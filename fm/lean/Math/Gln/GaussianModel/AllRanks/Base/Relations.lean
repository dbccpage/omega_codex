import Gln.GaussianModel.AllRanks.Base.FunctionField

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} (v : C.Var) {ι κ : Type} [Finite ι] [Finite κ]
  {I : Type*} {b ε : ℝ} {B B' X X' : Ω.Sub ι} {R R' : I → Ω.Sub ι}

def Sharp (w m ε : ℝ) (A : Ω.Sub Unit) : Prop :=
  ∀ ⦃B : Ω.Sub Unit⦄ ⦃b⦄, 0 ≤ b → TargetLe v B (b * w) → 1 - v.h0 B w / w - ε * (1 + b) ≤ pairHull v.const (4 * (1 + b) * m) A B

def Ample (m ε : ℝ) (A B : Ω.Sub Unit) : Prop := ∀ Λ ≥ 0, pairHull v.const (Λ * m) A B ≤ 1 - v.h0 B 1 + ε * (1 + Λ)

structure Net (I : Type*) where
  l : Filter I
  sites : Set Site
  error : I → ℝ
  mult : I → ℝ
  kernel : I → Ω.Sub Unit
  countable : sites.Countable
  on (i : I) : On sites (kernel i)
  error_pos (i : I) : 0 < error i
  mult_pos (i : I) : 0 < mult i
  tendsto : Tendsto error l (𝓝 0)
  sharp (i : I) : Sharp v 1 (mult i) (error i ^ 2) (kernel i)
  ample {B : Ω.Sub Unit} : v.Subbundle₃ B → ∀ᶠ i in l, Ample v (mult i) (error i ^ 2) (kernel i) B

variable {v} (N : Net v I)

structure Net.Small (B : Ω.Sub ι) (R : I → Ω.Sub ι) : Prop where
  bdl : v.Subbundle₃ B
  off : On N.sitesᶜ B
  const (i : I) : v.const (R i)
  share : Tendsto (fun i => N.mult i * exc (R i) ((N.kernel i).pow ι ⊔ B)) N.l (𝓝 0)

structure Net.Rel (B : Ω.Sub ι) (R : I → Ω.Sub ι) : Prop extends N.Small B R where
  rank : Tendsto (fun i => rk (R i)) N.l (𝓝 (v.h0 B 1))

def Net.Tracks (T : Frame Ω G P) (X : Ω.Sub ι) (R : I → Ω.Sub ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (B : _) (Y : _), N.Rel B Y ∧ (v.Γ T B).map f = X ∧ (fun i => (Y i).map f) = R

omit [Complete Ω] in
theorem isPacking_of_emb {L : Lin} [Ranked L] (j : Emb L Ω) {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking (j Φ)) : IsPacking Φ := by
  refine ⟨⟨packBase Φ, ?_⟩, ?_, ?_, ?_⟩ <;> apply j.isometry.injective <;> simp [p.packs.map_fst, p.target, p.functional, p.injective]

variable [IsRich Ω]

theorem h0_pack {Φ : Ω.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (c : v.const Φ) (x : v.Subbundle₃ B) (i : Indep B Φ) (w) : v.h0 (pack Φ B) w = v.h0 B w / Nat.card ι := by
  obtain ⟨L, _, j, h⟩ := exists_presents v
  obtain ⟨B, rfl⟩ := h.surjective x.1
  obtain ⟨Φ, rfl⟩ := h.surjective (v.const_le c)
  rw [h.const_iff] at c
  rw [h.bdl_iff] at x
  rw [← Hom.map_pack, h.h0_eq (Bdl.pack c.1 x), h.h0_eq x]
  replace p := isPacking_of_emb j.toEmb p
  simpa [p.packs.pack_bot] using p.h0_pack c ⟨Class.bot _, x, bot_le⟩ w (by simp) (by simpa [Indep] using i)

theorem targetLe_pack {Φ : Ω.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (c : v.const Φ) (x : TargetLe v B b) (i : Indep B Φ) : TargetLe v (pack Φ B) b := by
  obtain ⟨L, _, j, h⟩ := exists_presents v
  obtain ⟨B, rfl⟩ := h.surjective x.1.1
  obtain ⟨Φ, rfl⟩ := h.surjective (v.const_le c)
  rw [h.const_iff] at c
  rw [h.targetLe_iff] at x
  rw [← Hom.map_pack, h.targetLe_iff]
  replace p := isPacking_of_emb j.toEmb p
  exact ⟨Bdl.pack c.1 x.1, p.packs.pack_top ▸ (p.alike c ⟨x.1, Class.top _, le_top⟩ (by simpa [Indep] using i) (by simp)).le x.2⟩

theorem exists_targetLe (x : v.Subbundle₃ B) (p : 0 < ε) : ∃ b ≥ 0, ∃ X ≥ B, TargetLe v X b ∧ exc X B ≤ ε ∧ ∀ S, On S B → On S X := by
  obtain ⟨L, _, j, h⟩ := exists_presents v
  obtain ⟨B, rfl⟩ := h.surjective x.1
  have q : IsSubbundlePair B ⊤ := ⟨h.bdl_iff.1 x, Class.top _, le_top⟩
  obtain ⟨b, z, d⟩ := ((eventually_ge_atTop 0).and (Metric.tendsto_nhds.1 (tendsto_step_atTop q) ε p)).exists
  exact ⟨b, z, _, j.mono (le_step q b), h.targetLe_iff.2 ⟨bundle_step q b, slopesLe_step q b⟩, by simpa using (excess_le_dist₂ ..).trans d.le,
    fun S o => j.on (on_step q (j.on_iff.1 o) (Class.top _) b)⟩

namespace Net

theorem exists_packed (x : v.Subbundle₃ B) (o : On N.sitesᶜ B) : ∃ X : Ω.Sub Unit, v.Subbundle₃ X ∧ (∀ b, TargetLe v B b → TargetLe v X b) ∧ v.h0 B 1 = Nat.card ι * v.h0 X 1 ∧
    ∀ i, ∀ Λ ≥ 0, rawHull v.const Λ ⊤ ((N.kernel i).pow ι ⊔ B) = Nat.card ι * pairHull v.const Λ (N.kernel i) X := by
  cases isEmpty_or_nonempty ι
  · obtain rfl : B = ⊤ := rk_eq_card.1 ((rk_le_card B).antisymm (by simp))
    exact ⟨⊤, Class.top _, fun b _ => ⟨Class.top _, by simp +contextual⟩, by simp [v.h0_const (Class.top _)],
      fun i Λ p => by simpa using unnormalisedHull_eq_zero (Class.top _) p le_rfl⟩
  obtain ⟨S, s, oB⟩ := exists_on B
  obtain ⟨Φ, p, c, oΦ⟩ : ∃ Φ : Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ v.const Φ ∧ On (N.sites ∪ S)ᶜ Φ :=
    let ⟨Φ, p, c⟩ := v.rich.packings ι; let ⟨g, o⟩ := exists_on_compl (N.countable.union s) Φ; ⟨_, p.perm g, by simpa, o⟩
  have j := On.indep_compl (On.inr oB) oΦ
  have n : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨pack Φ B, v.Subbundle₃.pack (v.const_iff.1 c).1 x, fun b t => targetLe_pack p c t j, by rw [h0_pack p c x j, mul_div_cancel₀ _ n], fun i Λ z => ?_⟩
  have k := On.indep_compl (On.inl (N.on i)) oΦ
  rw [pairHull_eq (On.indep_compl (N.on i) ((On _).pack (On.mono oΦ (by simp)) o)), mul_comm, ← div_eq_iff n, ← rawHull_pack v.rich p c (by indep) z,
    p.packs.pack_sup (Indep.base (by indep)) j.base, p.packs.pack_pow k.symm, pow_unit]

variable {N}

theorem Small.eventually_lt (h : N.Small B R) (lt : v.h0 B 1 < b) : ∀ᶠ i in N.l, rk (R i) < b := by
  obtain ⟨δ, p, near⟩ := v.h0_le_add_of_excess_le h.bdl.1 1 (half_pos (sub_pos.2 lt))
  obtain ⟨t, t0, X, le, x, d, o⟩ := exists_targetLe h.bdl p
  obtain ⟨Y, -, y, e, hull⟩ := N.exists_packed x.1 (o _ h.off)
  filter_upwards [(((N.tendsto.pow 2).const_mul (Nat.card ι * (1 + t))).add (h.share.const_mul (4 * (1 + t)))).eventually_lt_const (u := (b - v.h0 B 1) / 2)
    (by simpa)] with i small
  have z : 0 ≤ 4 * (1 + t) * N.mult i := by have := N.mult_pos i; positivity
  linear_combination small + near X x.1.1 d - e - hull i _ z + (Nat.card ι : ℝ) * N.sharp i t0 (y _ (by simpa)) + rawHull_le (N := ⊤) (A := (N.kernel i).pow ι ⊔ B) z (h.const i) +
    unnormalisedHull_mono (k := v.const) z le_rfl (le_refl ⊤) (sup_le_sup_left le ((N.kernel i).pow ι)) + excess_of_ge₂ (le_top (a := R i)) + rk_top (L := Ω) (ι := ι)

theorem Small.rel {f : I → ℝ} (h : N.Small B R) (t : Tendsto f N.l (𝓝 (v.h0 B 1))) (l : ∀ᶠ i in N.l, f i ≤ rk (R i)) : N.Rel B R :=
  ⟨h, tendsto_order.2 ⟨fun _ lt => ((t.eventually_const_lt lt).and l).mono fun _ h => h.1.trans_le h.2, fun _ => h.eventually_lt⟩⟩

variable (N) in
theorem exists_rel (x : v.Subbundle₃ B) (o : On N.sitesᶜ B) : ∃ R, N.Rel B R ∧ ∀ S, On S B → ∀ i, On (N.sites ∪ S) (R i) := by
  obtain ⟨Y, y, -, e, hull⟩ := N.exists_packed x o
  have z (i) : 0 ≤ (N.error i)⁻¹ * N.mult i := (mul_pos (inv_pos.2 (N.error_pos i)) (N.mult_pos i)).le
  have m (i) := isMinimiser (k := v.const) (Class.top _) (z i) ((N.kernel i).pow ι ⊔ B)
  refine ⟨_, Small.rel (f := fun i => v.h0 B 1 - Nat.card ι * (N.error i ^ 2 + N.error i)) ⟨x, o, fun i => (m i).mem, ?_⟩
    (by simpa using (((N.tendsto.pow 2).add N.tendsto).const_mul (Nat.card ι : ℝ)).const_sub (v.h0 B 1)) ((N.ample y).mono fun i h => ?_),
    fun S o i => on_minimiser (z i) (Class.top _) ((On _).sup (On.inl ((On _).pow (N.on i))) (On.inr o))⟩
  · refine squeeze_zero (fun i => mul_nonneg (N.mult_pos i).le (exc_nonneg ..)) (fun i => ?_) (by simpa using N.tendsto.mul_const (Nat.card ι : ℝ))
    simpa [← inv_mul_le_iff₀ (N.error_pos i), mul_assoc] using (m i).mul_share_le.trans (unnormalisedHull_le_rk (z i))
  have := (m i).corank_le_unnormalisedHull
  rw [excess_of_ge₂ le_top, rk_top, hull i _ (z i)] at this
  linear_combination this + e + (Nat.card ι : ℝ) * (h _ (inv_pos.2 (N.error_pos i)).le + N.error i * mul_inv_cancel₀ (N.error_pos i).ne')

omit [IsRich Ω] in
theorem Small.of_le {Y : Ω.Sub κ} {S : I → Ω.Sub κ} (h : N.Small B R) (h' : N.Small B' R') (y : v.Subbundle₃ Y) (o : On N.sitesᶜ Y) (c : ∀ i, v.const (S i))
    (l : ∀ i, exc (S i) ((N.kernel i).pow κ ⊔ Y) ≤ exc (R i) ((N.kernel i).pow ι ⊔ B) + exc (R' i) ((N.kernel i).pow ι ⊔ B')) : N.Small Y S :=
  ⟨y, o, c, squeeze_zero (fun i => mul_nonneg (N.mult_pos i).le (exc_nonneg ..)) (fun i => mul_le_mul_of_nonneg_left (l i) (N.mult_pos i).le)
    (by simpa [mul_add] using h.share.add h'.share)⟩

namespace Rel
variable (h : N.Rel B R)
include h

theorem absorbs (s : N.Small B R') : Tendsto (fun i => exc (R' i) (R i)) N.l (𝓝 0) := by
  simpa [exc] using ((s.of_le h.toSmall h.bdl h.off (fun i => v.const.sup (s.const i) (h.const i)) fun i => excess_sup_le₂ ..).rel h.rank
    (.of_forall fun i => rk_mono le_sup_right)).rank.sub h.rank

protected theorem inf (h' : N.Rel B' R') : N.Rel (B ⊓ B') fun i => R i ⊓ R' i := by
  obtain ⟨S, s, -⟩ := N.exists_rel (v.Subbundle₃.inf h.bdl h'.bdl) ((On _).inf h.off h'.off)
  have key {X R} (r : N.Rel X R) (l : B ⊓ B' ≤ X) := r.absorbs (s.of_le s.toSmall r.bdl r.off s.const fun i =>
    le_add_of_le_of_nonneg (excess_mono₃ le_rfl (sup_le_sup_left l _)) (exc_nonneg ..))
  refine (h.of_le h'.toSmall s.bdl s.off (fun i => v.const.inf (h.const i) (h'.const i)) fun i => ?_).rel
    (by simpa using s.rank.sub ((key h inf_le_left).add (key h' inf_le_right))) (.of_forall fun i => ?_)
  · rw [sup_comm, inf_sup_pow (On.indep_compl (N.on i) h.off).symm (On.indep_compl (N.on i) h'.off).symm, sup_comm B, sup_comm B']; exact excess_inf_inf ..
  · linarith [inf_idem (S i) ▸ excess_inf_inf (S i) (S i) (R i) (R' i), excess_triangle₄ (S i) (R i ⊓ R' i) ⊥, excess_bot₂ (S i), excess_bot₂ (R i ⊓ R' i)]

protected theorem comap (f : Mat κ ι) : N.Rel (B.comap f) fun i => (R i).comap f := by
  obtain ⟨S, s, -⟩ := N.exists_rel (v.Subbundle₃.comap (f := f) h.bdl) ((On _).comap h.off)
  have e (i) : (N.kernel i).pow κ ⊔ B.comap f = ((N.kernel i).pow ι ⊔ B).comap f := by
    rw [sup_comm _ B, comap_sup_pow (On.indep_compl (N.on i) h.off).symm, sup_comm]
  have key := h.absorbs (s.of_le s.toSmall h.bdl h.off (fun i => v.const.map (f := f) (s.const i)) fun i =>
    le_add_of_le_of_nonneg (e i ▸ (excess_mono₃ le_rfl (map_le_iff.2 le_rfl)).trans (excess_map_le₃ ..)) (exc_nonneg ..))
  refine (h.of_le h.toSmall s.bdl s.off (fun i => v.const.comap (h.const i)) fun i => le_add_of_le_of_nonneg (e i ▸ excess_comap_le₄ ..) (exc_nonneg ..)).rel
    (by simpa using s.rank.sub key) (.of_forall fun i => ?_)
  linarith [(excess_mono₃ (map_le_iff.1 (le_refl ((S i).map f))) le_rfl).trans (excess_comap_le₄ f _ (R i)), excess_triangle₄ (S i) ((R i).comap f) ⊥, excess_bot₂ (S i), excess_bot₂ ((R i).comap f)]

end Rel

variable (N) in
omit [IsRich Ω] in
theorem rel_const (c : v.const X) (o : On N.sitesᶜ X) : N.Rel X fun _ => X :=
  ⟨⟨(v.const_iff.1 c).1, o, fun _ => c, by simp [excess_eq_zero₂.2 (le_sup_right (b := X)), tendsto_const_nhds]⟩, by simp [v.h0_const c, tendsto_const_nhds]⟩

structure Model (N : Net v I) (T : Frame Ω G P) : Prop where
  mem : T ∈ v.frames
  width : T.width = 1
  top : T.K 0 = ⊤
  sites : T.sites ⊆ N.sites

namespace Model
variable {T : Frame Ω G P} (m : N.Model T)
include m

omit [IsRich Ω] in
theorem dom (h : N.Rel B R) : v.dom T B := ⟨h.bdl.1, On.mono h.off (Set.compl_subset_compl.2 m.sites)⟩

omit [IsRich Ω] in
theorem const (c : v.const X) (o : On N.sitesᶜ X) : N.Tracks T X fun _ => X :=
  ⟨ι, _, 1, X, _, N.rel_const c o, by simp [v.Γ_const m.mem c (m.dom (N.rel_const c o)).2, m.top], by simp⟩

theorem inf_ker (h : N.Rel B R) (f : Mat ι κ) : N.Rel (B ⊓ ker f) (fun i => R i ⊓ ker f) ∧ v.Γ T (B ⊓ ker f) = v.Γ T B ⊓ ker f := by
  have r := N.rel_const (X := ker f) (by in_class) (by in_class)
  exact ⟨h.inf r, by simp [v.Γ_inf m.mem (m.dom h) (m.dom r), v.Γ_const m.mem (X := ker f) (by in_class) (by in_class), m.top]⟩

theorem rank (h : N.Tracks T X R) : Tendsto (fun i => rk (R i)) N.l (𝓝 (rk X)) := by
  obtain ⟨κ, _, f, B, R, h, rfl, rfl⟩ := h
  have u : T.unit = 1 := by simpa [m.top, m.width] using (T.rk_K 0).symm
  have e (X : Ω.Sub κ) : rk (X.map f) = rk X - rk (X ⊓ ker f) := by linarith [rk_exact f X]
  have ⟨r, k⟩ := m.inf_ker h f
  simpa only [e, ← k, v.rk_Γ m.mem (m.dom h), v.rk_Γ m.mem (m.dom r), u, m.width, one_mul] using h.rank.sub r.rank

theorem sup_inf (h : N.Tracks T X R) (h' : N.Tracks T X' R') : (N.Tracks T (X ⊔ X') fun i => R i ⊔ R' i) ∧ N.Tracks T (X ⊓ X') fun i => R i ⊓ R' i := by
  obtain ⟨κ, _, f, B, R, h, rfl, rfl⟩ := h
  obtain ⟨κ', _, f', B', R', h', rfl, rfl⟩ := h'
  have r : N.Rel (B.prod B') fun i => (R i).prod (R' i) := (h.comap .fst).inf (h'.comap .snd)
  have e := v.Γ_prod m.mem (m.dom h) (m.dom h')
  have ⟨r', e'⟩ := m.inf_ker r (f.comp .fst - f'.comp .snd)
  have sup (X : Ω.Sub κ) (Y) : (X.prod Y).map (f.comp .fst + f'.comp .snd) = X.map f ⊔ Y.map f' := by
    ext; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Sum.exists_sum]; simp [Function.comp_def]; grind
  have inf (X : Ω.Sub κ) (Y) : (X.prod Y ⊓ ker (f.comp .fst - f'.comp .snd)).map (f.comp .fst) = X.map f ⊓ Y.map f' := by
    ext; simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Sum.exists_sum]; simp [Function.comp_def, sub_eq_zero]; grind
  exact ⟨⟨_, _, _, _, _, r, by rw [e, sup], by simp only [sup]⟩, _, _, _, _, _, r', by rw [e', e, inf], by simp only [inf]⟩

theorem exc (h : N.Tracks T X R) (h' : N.Tracks T X' R') : Tendsto (fun i => exc (R i) (R' i)) N.l (𝓝 (exc X X')) := (m.rank (m.sup_inf h h').1).sub (m.rank h')

theorem dist (h : N.Tracks T X R) (h' : N.Tracks T X' R') : Tendsto (fun i => dist (R i) (R' i)) N.l (𝓝 (dist X X')) := by
  simpa only [dist_eq_excess_add_excess] using (m.exc h h').add (m.exc h' h)

end Model
end Net
end Grand.Base
