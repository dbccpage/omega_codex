import Gln.GaussianModel.AllRanks.Units.Reduction.Defs

namespace Maass.Curve.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Roch
open Grand.Reduce hiding pack
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {E E' : Divisor G P} {A B X : Ω.Sub ι} {ε : ℝ}

local notation "𝐊" => Grand.Reduce.pack v

theorem excMod_eq (E : Divisor G P) (A B : Ω.Sub ι) :
    v.excMod E A B = E.mass * exc (red ((𝐊).F.world.div ((𝐊).push E)) ((𝐊).ρ.emb A)) (red _ ((𝐊).ρ.emb B)) := by
  rw [excMod, ex, (𝐊).F.world.divisorDegree_div ((𝐊).div E), Divisor.mass_push]

theorem excMod_nonneg (E : Divisor G P) (A B : Ω.Sub ι) : 0 ≤ v.excMod E A B := v.excMod_eq E A B ▸ mul_nonneg E.mass_nonneg (exc_nonneg ..)

theorem excMod_le (E : Divisor G P) (a : v.field A) (b : v.field B) : v.excMod E A B ≤ E.mass * exc A B :=
  v.excMod_eq E A B ▸ mul_le_mul_of_nonneg_left ((Spec.excess_spec_le ..).trans ((𝐊).ρ.emb.exc_apply_apply a b).le) E.mass_nonneg

theorem le_excMod (E : Divisor G P) (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) : E.mass * exc A B ≤ v.excMod E A B + v.ht A + v.ht B := by
  rw [excMod]; let K := 𝐊
  have := le_ex (K.F.world.div_nonneg (K.push E)) (K.F.world.bdl_iff.2 ((K.ρ.subbundle_emb_iff a.1).2 a)) (K.F.world.bdl_iff.2 ((K.ρ.subbundle_emb_iff b.1).2 b))
  simpa [K.F.world.divisorDegree_div (K.div E), K.F.world.ht_eq, K.ρ.ht_eq a.1, K.ρ.ht_eq b.1, K.ρ.emb.exc_apply_apply a.1 b.1] using this

theorem excMod_mono (l : E' ≤ E) (A B : Ω.Sub ι) : v.excMod E' A B ≤ v.excMod E A B := by
  rw [excMod, excMod]; exact ex_mono ((𝐊).F.world.div_nonneg _) ((𝐊).F.world.div_mono (Divisor.push_mono _ _ l)) ..

theorem excMod_add (j : Disjoint E E') (A B : Ω.Sub ι) : v.excMod (E + E') A B = v.excMod E A B + v.excMod E' A B := by
  simp only [excMod, Pack.push, Divisor.push_add, map_add]
  exact ex_add (by rw [← IsFunctionFieldOf.div_inf, ← Divisor.push_inf, j.eq_bot]; exact (congrArg _ (Divisor.push_zero ..)).trans (map_zero _)) ..

theorem excMod_perm (g) (a : v.field A) (b : v.field B) : v.excMod E (perm g A) (perm g B) = v.excMod E A B := by
  rw [excMod, excMod, (𝐊).ρ.emb.map_perm g a, (𝐊).ρ.emb.map_perm g b, ex_perm (IsFunctionFieldOf.div_nonneg _ _)]

section
variable (m : T ∈ v.frames) (w : E.mass ≤ T.width) (a : v.dom T A)
include m w a

theorem K_le_reduce : (T.K E).pow ι ≤ v.reduce T E A := by
  have := (v.isRed_reduce m w a).K_le ((𝐊).fits m w)
  rwa [(𝐊).F.ext.K_push m.1, ← Lax.map_pow, Emb.le_iff] at this

theorem reduce_le : v.reduce T E A ≤ (T.K 0).pow ι := by
  have := (v.isRed_reduce m w a).below.le
  rwa [(𝐊).F.ext.K_zero m.1, ← Lax.map_pow, Emb.le_iff] at this

theorem rk_reduce : rk (v.reduce T E A) = T.unit * (Nat.card ι * (T.width - E.mass) + E.mass * rk A) := by
  have := (v.isRed_reduce m w a).rk_eq
  rwa [cap, Emb.rk_eq, Spec.rk_eq, (𝐊).ρ.emb.rk_eq a.1, (𝐊).F.ext.unit_eq m.1, (𝐊).F.ext.width_eq m.1, Divisor.mass_push] at this

theorem reduce_le_comap {B : Ω.Sub κ} {f : Mat ι κ} (b : v.dom T B) (l : A ≤ B.comap f) : v.reduce T E A ≤ (v.reduce T E B).comap f := by
  rw [← map_le_iff, ← (𝐊).F.ext.emb.le_iff, Hom.map_map]
  exact (v.isRed_reduce m w b).ge ((𝐊).fits m w) fun η p => (((v.isRed_reduce m w a).below η p).map f).mono
    (map_le_iff.2 (Lax.le_comap _ ((𝐊).ρ.emb.toPPoint.le_comap a.1 b.1 l))) le_rfl le_rfl

theorem reduce_mono (b : v.dom T B) (l : A ≤ B) : v.reduce T E A ≤ v.reduce T E B := by
  simpa using v.reduce_le_comap m w a (f := 1) b (by simpa)

theorem reduce_prod {B : Ω.Sub κ} (b : v.dom T B) : v.reduce T E (A.prod B) = (v.reduce T E A).prod (v.reduce T E B) := by
  have c := Class.prod _ a b
  refine eq_of_le_of_rk_le (le_inf (v.reduce_le_comap m w c a inf_le_left) (v.reduce_le_comap m w c b inf_le_right)) ?_
  rw [rk_prod, v.rk_reduce m w a, v.rk_reduce m w b, v.rk_reduce m w c, rk_prod, Nat.card_sum]; push_cast; linarith

theorem excess_reduce (b : v.dom T B) : exc (v.reduce T E A) (v.reduce T E B) = T.unit * v.excMod E A B := by
  have := (v.isRed_reduce m w a).excess_eq_of_isRed ((𝐊).fits m w) (v.isRed_reduce m w b)
  rwa [Emb.excess_hom_eq, (𝐊).F.ext.unit_eq m.1, Divisor.mass_push, mul_assoc, ← excMod_eq] at this

theorem dist_reduce_le (b : v.dom T B) : dist (v.reduce T E A) (v.reduce T E B) ≤ T.unit * E.mass * dist A B := by
  rw [dist_eq_excess_add_excess, v.excess_reduce m w a b, v.excess_reduce m w b a, ← mul_add, mul_assoc, dist_eq_excess_add_excess, mul_add E.mass]
  exact mul_le_mul_of_nonneg_left (add_le_add (v.excMod_le E a.1 b.1) (v.excMod_le E b.1 a.1)) T.unit_pos.le

theorem Γ_le_reduce : v.Γ T A ≤ v.reduce T E A := by
  rw [← (𝐊).F.ext.emb.le_iff, ← (𝐊).Γ_eq m a]
  exact (v.isRed_reduce m w a).ge ((𝐊).fits m w) (Near.of_Γ ((𝐊).off m a)).below

theorem exc_reduce_sections_le_h1 (b : v.Subbundle₃ A) : exc (v.reduce T E A) (v.Γ T A ⊔ (T.K E).pow ι) ≤ T.unit * v.h1 A (T.width - E.mass) := by
  rw [excess_of_ge₂ (sup_le (v.Γ_le_reduce m w a) (v.K_le_reduce m w a)), v.rk_reduce m w a, rk_Γ_sup m a w, ← mul_sub, h1]
  exact mul_le_mul_of_nonneg_left (by linarith [v.le_ht b T.width]) T.unit_pos.le

theorem reduce_const (c : v.const A) : v.reduce T E A = T.mark E A := .symm <|
  eq_of_le_of_rk_le (sup_le (v.K_le_reduce m w a) (v.Γ_const m c a.2 ▸ v.Γ_le_reduce m w a)) (by rw [v.rk_reduce m w a, T.rk_mark a.2 w])

theorem reduce_move (g) : v.reduce (T.move g) E (perm g A) = perm g (v.reduce T E A) := by
  have m' := v.move_mem m g
  have a' : v.dom (T.move g) (perm g A) := ⟨v.field.perm_mem g a.1, by rw [Frame.move_sites, ← Equiv.image_compl]; exact On.image a.2 g⟩
  refine (eq_of_le_of_rk_le ?_ (by simp [v.rk_reduce m' w a', v.rk_reduce m w a])).symm
  refine (𝐊).F.ext.emb.le_iff.1 ((v.isRed_reduce m' w a').ge ((𝐊).fits m' w) fun η p => ?_)
  rw [(𝐊).frame_move m, (𝐊).ρ.emb.map_perm g a.1, SitedFieldEmbedding.map_perm]
  exact ((v.isRed_reduce m w a).below η p).perm ((𝐊).div E) g

theorem on_reduce {R : Set Site} (o : On R A) : On (T.sites ∪ R) (v.reduce T E A) := by
  obtain ⟨S, l, c, o⟩ := On.exists_countable o
  refine ⟨T.sites ∪ S, Set.union_subset_union_right _ l, T.countable.union c, fun g h => ?_⟩
  rw [← v.reduce_move m w a, move_eq fun s i => h s (.inl i), On.fixed o fun s i => h s (.inr i)]

theorem reduce_anti (l : E' ≤ E) : v.reduce T E A ≤ v.reduce T E' A :=
  have w' := (Divisor.mass_mono l).trans w
  (𝐊).F.ext.emb.le_iff.1 ((v.isRed_reduce m w' a).ge ((𝐊).fits m w') fun η p => ((v.isRed_reduce m w a).below η p).anti ((𝐊).div E) (Divisor.push_mono _ _ l))

theorem small_dist_carry {B B'} (b : Bridge v T T' E B B' A) :
    Roch.Small fun α => dist (carry T T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι)) (v.reduce T E A ⊓ (T'.K (B' + cut B α)).pow ι) := fun η p => by
  have b' := (𝐊).bridge m a.1 b
  have d := ((𝐊).div B').add ((𝐊).div B)
  have q : 0 < η / 3 := by positivity
  filter_upwards [b'.near_carry (𝐊).F.world ((𝐊).fits m w) d ((𝐊).off m a) q, b'.small_rk (𝐊).F.world ((𝐊).fits m w) d ((𝐊).off m a) _ q, b.thin_mass] with α x y e
  replace x := (v.isRed_reduce m w a).excess_le_of_near ((𝐊).fits m w) x
  rw [(𝐊).carry_eq m a.1 b] at x y
  rw [← (red _).rk_eq ((𝐊).ρ.emb A), ← (v.isRed_reduce m w a).rk_eq, Emb.rk_eq, Emb.rk_eq, (𝐊).F.ext.unit_eq b.mem.1] at y
  have o : On T'.sitesᶜ (v.reduce T E A) := by sites [v.on_reduce m w a b.off, b.apart]
  rw [dist_eq_two_mul_excess, rk_inf_pow (indep_K o _), rk_K_cut e, excess_inf_of_le₂ (S := carry ..) (inf_le_right.trans (pow_mono inf_le_left))]
  rw [Emb.excess_hom_eq] at x; linarith

omit m w a in
theorem _root_.Grand.Reduce.tendsto_of_dist_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {f : ℕ → α} {g : ℕ → β} {a b} (t : Tendsto f atTop (𝓝 a))
    (c : ℝ) (h : ∀ k, dist (g k) b ≤ c * dist (f k) a) : Tendsto g atTop (𝓝 b) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h (mul_zero c ▸ (tendsto_iff_dist_tendsto_zero.1 t).const_mul c))

theorem exists_seq_generated {R : Set Site} (o : On R A) : ∃ B : ℕ → Ω.Sub ι, (∀ k, v.dom T (B k) ∧ On R (B k) ∧ Generated v (B k)) ∧ Tendsto B atTop (𝓝 A) ∧
    Tendsto (fun k => v.reduce T E (B k)) atTop (𝓝 (v.reduce T E A)) := by
  choose B b o g d using fun k : ℕ => exists_generated a.1 (On.inter a.2 o) (ε := 1 / (k + 1)) (by positivity)
  have t := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_comm ..).trans_le (d k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have b (k) : v.dom T (B k) := ⟨b k, On.mono (o k) Set.inter_subset_left⟩
  exact ⟨B, fun k => ⟨b k, On.mono (o k) Set.inter_subset_right, g k⟩, t, tendsto_of_dist_le t _ fun k => v.dist_reduce_le m w (b k) a⟩

theorem reduce_mem {N : SubField Ω} (l : v.const ≤ N) (k : ∀ T ∈ v.frames, N (T.K E)) : N (v.reduce T E A) := by
  obtain z | pos := le_or_gt T.width 0
  · rw [eq_bot_of_nonpos (v.reduce_le m w a) z]; exact Class.bot _
  wlog g : Generated v A generalizing A
  · obtain ⟨B, b, -, t⟩ := v.exists_seq_generated m w a a.2
    exact (N.closed ι).mem_of_tendsto t (.of_forall fun k => this (b k).1 (b k).2.2)
  obtain ⟨W, h⟩ := g.exists_bridge pos
  obtain ⟨T', m', e, d, o⟩ := exists_frame_apart v T A W
  obtain ⟨β, β', b⟩ := h T' m' e d o v.base E
  replace b := b E le_rfl w
  refine (N.closed ι).closure_subset (Metric.mem_closure_iff.2 fun η p => ?_)
  have u := T'.unit_pos
  obtain ⟨α, h, e, q⟩ := ((v.small_dist_carry m w a b (η / 2 * T'.unit) (by positivity)).and (b.thin_mass.and thin_mass_pos)).exists
  have r := (v.rational_base.div β).mono (cut_le _ α)
  have cU := v.const_K m' ((v.rational_base.div β').add r)
  have n : N (carry T T' (β.about v.base) (β'.about v.base) α (v.Γ T' A ⊔ (T'.K E).pow ι)) := by
    have := l cU; have := l (v.const_K m r); have := l (v.const_K_zero m); have := l (v.const_K m' (v.rational_base.div β'))
    have := l (Ground.const_D m' m d α); have := l (v.const_Γ T' A); have := k T' m'
    unfold carry; in_class
  beta_reduce at h
  generalize carry T T' _ _ α (v.Γ T' A ⊔ (T'.K E).pow ι) = X at n h
  have rU := rk_K_cut e
  have oS := v.on_reduce m w a o
  obtain ⟨R, cR, oX, oS'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (v.reduce T E A)))
  obtain ⟨c, i, new⟩ := v.rich.exists_cancel (Class.bot _) cU (bot_lt_iff_ne_bot.2 (rk_eq_zero.not.1 (rU ▸ (mul_pos u q).ne'))) T'.countable (Class.bot _) (T'.on_K _) cR
  refine ⟨c.down X, (i.mono (P' := N.toClass) @l).down (Class.bot _) n, ?_⟩
  rw [dist_comm, ← c.down_off (Y := v.reduce T E A) (by sites), ← c.down_inf_source (v.reduce T E A)]
  refine (c.dist_down_le (by sites) (by sites)).trans_lt ?_
  rw [rU, rk_bot, sub_zero, div_lt_iff₀ (mul_pos u q)]; nlinarith [mul_pos u q]

theorem const_reduce (d : v.Div E) : v.const (v.reduce T E A) := v.reduce_mem m w a le_rfl fun _ m => v.const_K m d

omit w

theorem reduce_sup_K (w : E.mass + E'.mass ≤ T.width) (j : Disjoint E E') : v.reduce T E A ⊔ (T.K E').pow ι = (T.K 0).pow ι := by
  have l := le_of_add_le_of_nonneg_left w E'.mass_nonneg
  refine (sup_le (v.reduce_le m l a) (pow_mono (T.K_le _))).antisymm (le_trans ?_ (sup_le_sup_right (v.K_le_reduce m l a) _))
  rw [← pow_sup, ← T.K_inf (by rwa [Divisor.sup_eq_add j, Divisor.mass_add]), j.eq_bot]; rfl

theorem reduce_add (w : E.mass + E'.mass ≤ T.width) (j : Disjoint E E') : v.reduce T (E + E') A = v.reduce T E A ⊓ v.reduce T E' A := by
  have l := le_of_add_le_of_nonneg_left w E'.mass_nonneg
  have l' := le_of_add_le_of_nonneg_right w E.mass_nonneg
  have s := (E.mass_add E').trans_le w
  refine eq_of_le_of_rk_le (le_inf (v.reduce_anti m s a le_self_add) (v.reduce_anti m s a le_add_self)) ?_
  have x := rk_sup_add_inf (v.reduce T E A) (v.reduce T E' A)
  have y := rk_mono (sup_le_sup_left (v.K_le_reduce m l' a) (v.reduce T E A))
  rw [v.reduce_sup_K m a w j, rk_pow, T.rk_K_of_le ((Divisor.mass_mono zero_le).trans l), Divisor.mass_zero] at y
  rw [v.rk_reduce m l a, v.rk_reduce m l' a] at x
  rw [v.rk_reduce m s a, Divisor.mass_add]; linarith

theorem reduce_sub (w : E.mass + E'.mass ≤ T.width) (j : Disjoint E E') (d : v.Div E') :
    v.reduce (T.sub E') E A = v.reduce T E A ⊓ (T.K E').pow ι := by
  have l := le_of_add_le_of_nonneg_left w E'.mass_nonneg
  have l' : E.mass ≤ (T.sub E').width := le_sub_iff_add_le.2 w
  have m' := v.sub_mem m d
  refine eq_of_le_of_rk_le (le_inf ?_ (by simpa using v.reduce_le m' l' a)) ?_
  · refine (𝐊).F.ext.emb.le_iff.1 ((v.isRed_reduce m l a).ge ((𝐊).fits m l) fun η p => .of_sub ?_ ((𝐊).mem m) ((𝐊).div E'))
    exact (𝐊).frame_sub m E' ▸ (v.isRed_reduce m' l' a).below η p
  have x := rk_sup_add_inf (v.reduce T E A) ((T.K E').pow ι)
  rw [v.reduce_sup_K m a w j, rk_pow, rk_pow, T.rk_K_of_le ((Divisor.mass_mono zero_le).trans l), T.rk_K_of_le (le_of_add_le_of_nonneg_right w E.mass_nonneg),
    Divisor.mass_zero, v.rk_reduce m l a] at x
  rw [v.rk_reduce m' l' a, Frame.sub_unit, Frame.sub_width]; linarith

end

theorem dist_reduce_val (a : v.field A) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, α.mass ≤ T.width → On T.sitesᶜ A → ∀ y,
    dist (v.reduce T (α.about y) A) (T.mark (α.about y) (v.val y A)) ≤ ε * T.unit * α.mass := by
  filter_upwards [(𝐊).F.world.distAt_val ((𝐊).ρ.emb A) p, thin_mass_pos] with α h q T m w o y
  have w' := (α.mass_about y).trans_le w
  have r := v.isRed_reduce m w' ⟨a, o⟩
  generalize 𝐊 = K at h r
  have c := K.fits m w'
  replace h := h _ (K.F.rational y)
  rw [K.val_eq a, ← Divisor.push_about _ K.F.ext.injective, distAt_eq ⟨K.F.world.div_nonneg _, by rw [K.F.world.divisorDegree_div (K.div _)]; simpa⟩, dist_eq_excess_add_excess] at h
  have o' : On (K.F.ext.frame T).sitesᶜ (K.F.ext.emb (v.val y A)) := K.F.ext.sites_eq m.1 ▸ SitedFieldEmbedding.on _ ((v.val y).on a o)
  obtain ⟨S, s⟩ := exists_isRed K.F.world c o'
  have e : K.F.ext.emb (T.mark (α.about y) (v.val y A)) = (K.F.ext.frame T).mark (K.push (α.about y)) (K.F.ext.emb (v.val y A)) := by
    rw [Frame.mark, Frame.mark, K.F.ext.K_push m.1, K.F.ext.K_zero m.1]; simp
  rw [eq_of_le_of_rk_le (a := Frame.mark ..) (sup_le (s.K_le c) (K.F.var.Γ_const c.mem (K.F.const_eq ▸ K.F.ext.emb.range_self _) o' ▸ s.ge c (Near.of_Γ o').below))
    (by rw [s.rk_eq, Frame.rk_mark _ o' c.le, Spec.rk_eq, cap])] at e
  rw [← K.F.ext.emb.dist_eq, e, dist_eq_excess_add_excess, r.excess_eq_of_isRed c s, s.excess_eq_of_isRed c r, ← mul_add, K.F.ext.unit_eq m.1, Divisor.mass_push, Divisor.mass_about]
  linarith [mul_le_mul_of_nonneg_left h (cell_nonneg T α)]

variable (m : T ∈ v.frames) (a : v.dom T A) {ψ : Profile G} (w : ψ.mass ≤ T.width)
include m a w

theorem field_reduce : v.field (v.reduce T (ψ.about v.pt) A) := v.reduce_mem m (by simpa) a v.const_le fun _ m => v.field_K m ψ

theorem val_reduce (y : P) : v.val y (v.reduce T (ψ.about v.pt) A) = v.reduce T (ψ.about y) A := by
  have l (y : P) := (ψ.mass_about y).trans_le w
  obtain z | pos := le_or_gt T.width 0
  · simp [eq_bot_of_nonpos (v.reduce_le m (l _) a) z]
  wlog g : Generated v A generalizing A
  · obtain ⟨B, b, t, s⟩ := v.exists_seq_generated m (l y) a a.2
    refine tendsto_nhds_unique (tendsto_of_dist_le t (T.unit * (ψ.about v.pt).mass) fun k => ?_) s
    rw [← this (b k).1 (b k).2.2]
    exact ((v.val y).dist_le (v.field_reduce m (b k).1 w) (v.field_reduce m a w)).trans (v.dist_reduce_le m (l _) (b k).1 a)
  have f := v.field_reduce m a w
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_pos_le_add fun η p => ?_)))
    (by simp [(v.val y).rk_eq f, v.rk_reduce m (l _) a])
  obtain ⟨W, h⟩ := g.exists_bridge pos
  obtain ⟨T', m', e, d, o⟩ := exists_frame_apart v T A W
  obtain ⟨β, β', h⟩ := h T' m' e d o v.base (ψ.about v.pt + ψ.about y)
  have b := h _ le_self_add (l _); have b' := h _ le_add_self (l _)
  have u := T'.unit_pos
  have q : 0 < η / 2 * T'.unit := by positivity
  obtain ⟨α, h, h', e, q⟩ := ((v.small_dist_carry m (l _) a b _ q).and ((v.small_dist_carry m (l _) a b' _ q).and (b.thin_mass.and thin_mass_pos))).exists
  have r := (v.rational_base.div β).mono (cut_le _ α)
  have c₁ := v.const_K m' ((v.rational_base.div β').add r); have c₂ := v.const_K m r; have c₃ := v.const_K_zero m
  have c₄ := v.const_K m' (v.rational_base.div β'); have c₅ := Ground.const_D m' m d α
  let R (X Y : Ω.Sub ι) := v.field X ∧ v.val y X ≤ Y
  have inf {X Y} {Q : Ω.Sub Unit} (h : R X Y) (c : v.const Q) : R (X ⊓ Q.pow ι) (Y ⊓ Q.pow ι) := have c := Class.pow _ (κ := ι) c
    ⟨Class.inf _ h.1 (v.const_le c), ((v.val y).inf_le h.1 (v.const_le c)).trans (inf_le_inf h.2 (v.val_const y c).le)⟩
  have sup {X Y X' Y'} (h : R X Y) (h' : R X' Y') (e : rk (X ⊔ X') ≤ rk (v.val y X ⊔ v.val y X')) : R (X ⊔ X') (Y ⊔ Y') := ⟨Class.sup _ h.1 h'.1,
    (eq_of_le_of_rk_le ((v.val y).sup_le h.1 h'.1) (by rwa [(v.val y).rk_eq (Class.sup _ h.1 h'.1)])).ge.trans (sup_le_sup h.2 h'.2)⟩
  have k : v.val y ((T'.K (ψ.about v.pt)).pow ι) = (T'.K (ψ.about y)).pow ι := by rw [(v.val y).map_pow (v.field_K m' ψ), v.val_K y m']
  have l' (y : P) : (ψ.about y).mass ≤ T'.width := (l y).trans (b.mass' ▸ le_add_of_nonneg_left (Divisor.mass_nonneg _))
  have x := inf (inf (sup ⟨v.const_le (v.const_Γ T' A), (v.val_const y (v.const_Γ T' A)).le⟩ ⟨Class.pow _ (v.field_K m' ψ), k.le⟩
    (by rw [k, v.val_const y (v.const_Γ T' A)]; simp [rk_Γ_sup m' ⟨a.1, o⟩ (l' _)])) c₄) c₂
  have c := Class.pow _ (κ := ι) c₅
  have x : R (carry T T' (β.about v.base) (β'.about v.base) α _) (carry T T' (β.about v.base) (β'.about v.base) α _) :=
    inf (sup x ⟨v.const_le c, (v.val_const y c).le⟩ (by
      have z := inf_le_inf_right ((T'.D T α).pow ι) (x.2.trans inf_le_right)
      rw [← pow_inf, inf_comm (T.K _), Frame.D_inf_K d (by rw [Divisor.mass_add] at e; linarith [b.mass']), pow_bot, le_bot_iff] at z
      rw [v.val_const y c, eq_sub_of_add_eq (rk_sup_add_inf (v.val y _) _), z, rk_bot, sub_zero, (v.val y).rk_eq x.1]
      exact rk_sup_le ..)) (Class.inf _ c₁ c₃)
  have off (y) : On T'.sitesᶜ (v.reduce T (ψ.about y) A) := by sites [v.on_reduce m (l y) a o]
  have t := ((v.val y).exc_value_le₂ (Class.inf _ f (Class.pow _ (κ := ι) (v.const_le c₁))) x.1).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le h))
  have t := (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_rfl x.2).trans t) ((excess_le_dist₂ ..).trans h'))
  rw [(v.val y).map_inf_pow f (v.const_le c₁) (indep_K (off _) _), v.val_const y c₁, excess_inf_pow₃ (indep_K ((v.val y).on f (off _)) _) (indep_K (off _) _),
    rk_K_cut e] at t
  exact le_of_mul_le_mul_right (by linarith) (mul_pos u q)

variable {v} [Tensor Ω'] [Complete Ω'] [IsRich Ω']

theorem Hom.reduce_level [MulAction G' P'] [Points G' P'] {C' : Curve Ω' G' P'} {v' : C'.Var} {l : G.Level G'} (ρ : v.Hom v' l)
    (thin : Tendsto l.profile (thin G) (thin G')) {U : Frame Ω' G' P'} (u : U ∈ v'.frames) (h : l.Maps (ρ.emb ·) T v.pt U v'.pt) (o : On U.sitesᶜ A) :
    v'.reduce U ((l.profile ψ).about v'.pt) (ρ.emb A) = ρ.emb (v.reduce T (ψ.about v.pt) A) := by
  have sc := l.scale_pos
  have le := (ψ.mass_about v.pt).trans_le w
  have le' : ((l.profile ψ).about v'.pt).mass ≤ U.width := by simpa [h.width, sc]
  have dom {A : Ω.Sub ι} (a : v.field A) (o : On U.sitesᶜ A) : v'.dom U (ρ.emb A) := ⟨ρ.field a, ρ.emb.toPPoint.on a o⟩
  obtain z | pos := le_or_gt T.width 0
  · rw [eq_bot_of_nonpos (v.reduce_le m le a) z, eq_bot_of_nonpos (v'.reduce_le u le' (dom a.1 o)) (h.width ▸ mul_nonpos_of_nonneg_of_nonpos sc.le z)]; simp
  wlog g : Generated v A generalizing A
  · obtain ⟨B, b, t, s⟩ := v.exists_seq_generated m le a o
    refine tendsto_nhds_unique (tendsto_of_dist_le t (U.unit * ((l.profile ψ).about v'.pt).mass) fun k => ?_)
      ((ρ.emb.tendsto_iff (.of_forall fun k => v.field_reduce m (b k).1 w) (v.field_reduce m a w)).2 s)
    rw [← this (b k).1 (b k).2.1 (b k).2.2, ← ρ.emb.dist_eq (b k).1.1 a.1]
    exact v'.dist_reduce_le u le' (dom (b k).1.1 (b k).2.1) (dom a.1 o)
  have f := v.field_reduce m a w
  refine eq_of_forall_dist_le fun η p => ?_
  obtain ⟨W, b⟩ := g.exists_bridge pos
  obtain ⟨T', m', U', u', e, h', d, d', o₁, o₂⟩ : ∃ T' ∈ v.frames, ∃ U' ∈ v'.frames, W ≤ T'.width ∧ l.Maps (ρ.emb ·) T' v.pt U' v'.pt ∧
      Disjoint T'.sites (T.sites ∪ U.sites) ∧ Disjoint U'.sites (T.sites ∪ U.sites) ∧ On T'.sitesᶜ A ∧ On U'.sitesᶜ A := by
    obtain ⟨T', m', U', u', e, h'⟩ := ρ.wide W
    obtain ⟨R, c, oR⟩ := exists_on A
    obtain ⟨g, j⟩ := Site.exists_disjoint (T'.countable.union U'.countable) ((T.countable.union U.countable).union c)
    rw [Set.image_union] at j
    refine ⟨_, v.move_mem m' g, _, v'.move_mem u' g, e, h'.move (v.field_K m') g, ?_, ?_, ?_, ?_⟩ <;> rw [Frame.move_sites] <;> sites
  obtain ⟨d, d₂⟩ := Set.disjoint_union_right.1 d
  obtain ⟨β, β', b⟩ := b T' m' e d o₁ v.pt (ψ.about v.pt)
  replace b := b _ le_rfl le
  have b' : Bridge v' U U' ((l.profile ψ).about v'.pt) ((l.profile β).about v'.pt) ((l.profile β').about v'.pt) (ρ.emb A) := by
    refine ⟨u', by sites, h.width ▸ mul_pos sc pos, by simp [h.width, ← b.mass], by simp [h.width, h'.width, ← b.mass', mul_add], ?_, ρ.emb.toPPoint.on a.1 o₂, ?_⟩
    · obtain ⟨V, n, V', -, e, k⟩ := ρ.wide ((β' + β).mass + ψ.mass + 1)
      rw [← Divisor.about_add, ← l.profile_add]
      exact k.disjoint (v.field_K n) (by linarith) (Divisor.about_add β' β v.pt ▸ b.free)
    · have := b.full
      simp only [Divisor.mass_about, l.mass_profile] at this ⊢
      rw [h'.width, ← mul_sub, ρ.h0_eq a.1, ρ.h0_eq a.1, ← mul_sub, this, ρ.emb.rk_eq a.1, mul_assoc]
  have uu := U'.unit_pos
  obtain ⟨α, x, y, e, q⟩ := ((v.small_dist_carry m le a b (η / 2 * U'.unit * l.scale) (by positivity)).and (thin.eventually
    ((v'.small_dist_carry u le' (dom a.1 o) b' (η / 2 * U'.unit) (by positivity)).and (b'.thin_mass.and thin_mass_pos)))).exists
  have c : cut (β.about v.pt) α = ((1 - α.mass / β.mass) • β).about v.pt := by simp [cut, Divisor.about_smul]
  have c' : cut ((l.profile β).about v'.pt) (l.profile α) = (l.profile ((1 - α.mass / β.mass) • β)).about v'.pt := by
    simp [cut, Divisor.about_smul, l.profile_smul, mul_div_mul_left _ _ sc.ne']
  have k := v.field_K m; have k' := v.field_K m'; have k₀ := v.const_le (v.const_K_zero m)
  have kD := v.const_le (Ground.const_D m' m d α); have kΓ := v.const_le (v.const_Γ T' A)
  have K := h.K; have K' := h'.K; have K₀ := h.K_zero
  have D := ρ.Γ_eq m u h ⟨k' α, On.compl (T'.on_K _) d.symm⟩ (On.compl (T'.on_K _) d₂.symm)
  rw [K', v'.Γ_K u u' b'.apart.symm, v.Γ_K m m' d.symm] at D
  have r := rk_K_cut e
  beta_reduce at x y
  rw [carry, c, ← Divisor.about_add] at x
  rw [carry, c', ← Divisor.about_add, ← l.profile_add, D, ρ.Γ_eq m' u' h' ⟨a.1, o₁⟩ o₂] at y
  rw [c', ← Divisor.about_add, ← l.profile_add] at r
  rw [← ρ.emb.dist_eq (by in_class) (by in_class)] at x
  simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, PHom.map_pow, K, K', K₀] at x
  have t := (dist_triangle_left ..).trans (add_le_add y x)
  rw [dist_inf_pow (indep_K (by sites [v'.on_reduce u le' (dom a.1 o) b'.off]) _)
    (indep_K (X := ρ.emb _) (ρ.emb.toPPoint.on f (by sites [v.on_reduce m le a o₂])) _), r, l.mass_profile] at t
  rw [l.mass_profile] at q
  exact le_of_mul_le_mul_right (by linarith) (mul_pos uu q)

theorem Hom.reduce_eq [MulAction G P'] [Points G P'] {C' : Curve Ω' G P'} {v' : C'.Var} (ρ : v.Hom v' (.refl G))
    {T' : Frame Ω' G P'} (m' : T' ∈ v'.frames) (h : (HaarGroup.Level.refl G).Maps (ρ.emb ·) T v.pt T' v'.pt) (o : On T'.sitesᶜ A) :
    v'.reduce T' (ψ.about v'.pt) (ρ.emb A) = ρ.emb (v.reduce T (ψ.about v.pt) A) := by
  simpa using ρ.reduce_level m a w (tendsto_id.congr fun _ => (HaarGroup.Level.profile_refl _).symm) m' h o

end Maass.Curve.Var
