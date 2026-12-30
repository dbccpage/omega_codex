import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Defs

noncomputable section

namespace FormsAsCovers.Cover.Eqns
open GaussianFoundations GaussianFoundations.Galois Rules Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow FormsAsCovers.Powers.Bands
open scoped Pointwise

variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {α A : Z → ℝ} {η ε d : ℝ}

theorem eventually_apart (a : HasCompactSupport A) (b : HasCompactSupport α) : ∀ᶠ u in cocompact Z, ∀ σ, A σ = 0 ∨ Z.shift u α σ = 0 := by
  filter_upwards [(b.isCompact.inv.mul a.isCompact).compl_mem_cocompact] with u m σ
  by_contra! h
  exact m ⟨_, Set.inv_mem_inv.2 (subset_closure h.2), _, subset_closure h.1, by simp⟩

section
variable {C : Square L Z} (F : Rules.Factor C) {N X : L.Sub Unit}

theorem mass_mul_excess_le (a : IsProfile α) (n : C.Const N) (x : C.Const X) (o : On F.sitesᶜ X) (p : 0 ≤ d)
    (h : ∀ A, IsProfile A → d ≤ mass A → N ⊓ (F.K A ⊔ X) ≤ X) : mass α * exc N X ≤ (d + mass α) * exc N (F.K α ⊔ X) := by
  have cells (m : ℕ) : ∃ A, IsProfile A ∧ mass A = m * mass α ∧ exc N (F.K A ⊔ X) ≤ m * exc N (F.K α ⊔ X) := by
    induction m with
    | zero => exact ⟨0, IsOpenProfile.zero.profile, by simp [exc]⟩
    | succ m ih =>
      obtain ⟨A, b, e, l⟩ := ih
      obtain ⟨u, k⟩ := (eventually_apart b.3 a.3).exists
      have s := a.shift u
      have z : A ⊓ Z.shift u α = 0 := funext fun σ => by have := b.1 σ; have := s.1 σ; have := k σ; simp only [Pi.inf_apply, Pi.zero_apply] at *; grind
      have t := (C.tr u).exc_apply_apply (C.const_alg n) (Class.sup _ (F.alg_K α) (C.const_alg x))
      rw [PHom.map_sup _ (F.alg_K α) (C.const_alg x), C.tr_const u n, C.tr_const u x, F.tr_K a] at t
      have := mass_sup_add_inf b s
      rw [z, mass_zero, mass_shift] at this
      refine ⟨_, b.sup s, by push_cast; linarith, ?_⟩
      grw [F.K_sup b s, inf_sup_indep F.indep F.indep, excess_inf_le₂, l, t]; push_cast; linarith
  obtain e | pos := (mass_nonneg a).eq_or_lt
  · rw [← e, zero_mul]; exact mul_nonneg (by positivity) (by simp)
  obtain ⟨A, b, e, l⟩ := cells ⌈d / mass α⌉₊
  have k := rk_mono (le_inf inf_le_left (h A b (e ▸ (div_le_iff₀ pos).1 (Nat.le_ceil _))))
  calc _ ≤ mass α * ((d / mass α + 1) * exc N (F.K α ⊔ X)) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (l.trans (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by simp)))) pos.le
        rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
    _ = _ := by field_simp

end

variable [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} {J J' : L.Place → ℝ}

theorem excMod_moves {P : Class L} {σ : PartialRankEmbedding P L} {l} (s : Graph.Base.Stretches σ l) (h : Graph.Base.Moves σ J J') {X Y : L.Sub ι} (x : P X) (y : P Y) :
    excMod J' (σ X) (σ Y) = l * excMod J X Y := by
  obtain ⟨I, I', a, t, t'⟩ := h
  have len {F F' : L.Sheaf ι} (f : Twin σ F F') : lenMod J' F' = l * lenMod J F := by
    have (n : ℕ) : ∃ g, Sheaf.Apart (move g (I n)) F ∧ Sheaf.Apart (move g (I' n)) F' := (f.exists_product s.1 (a n)).imp fun _ h => ⟨h.1.symm, h.2.1.symm⟩
    choose g d d' using this
    have pow {G G' : L.Sheaf Unit} (k : Twin σ G G') : Twin σ (G.pow ι) (G'.pow ι) := by
      classical
      have := Fintype.ofFinite ι
      have e (G : L.Sheaf Unit) : G.pow ι = Finset.univ.inf fun i : ι => G.comap (.pull fun _ => i) := le_antisymm (Finset.le_inf fun i _ _ m => by simpa using mem_pow.1 m i)
        fun _ m => mem_pow.2 fun i => by simpa using Finset.inf_le (f := fun i : ι => G.comap (.pull fun _ => i)) (Finset.mem_univ i) m
      rw [e, e]
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => exact .top
      | insert _ _ _ ih => simpa only [Finset.inf_insert] using (k.comap s.1 _).inf s.1 ih
    have := tendsto_nhds_unique ((Vanishing.tendsto_height_inf (t'.move g) d').congr fun n => s.height_eq (f.inf s.1 (pow ((a n).move s.1 _))))
      ((Vanishing.tendsto_height_inf (t.move g) d).const_mul l)
    rw [s.height_eq f] at this; linarith
  rw [excMod_eq t'.1 t'.2 (s.isBundleCondition x) (s.isBundleCondition y), excMod_eq t.1 t.2 (s.bdl x) (s.bdl y), len ((twin_sheaf x).sup s.1 (twin_sheaf y)), σ.rk_eq y,
    tendsto_nhds_unique (t'.height.congr fun n => s.height_eq (a n)) (t.height.const_mul l)]
  ring

theorem excMod_sup_pow (i : Integrable J) (p : 0 ≤ᵐ[volume] J) {K B Y : L.Sub Unit} {S} (k : Bdl K) (b : Bdl B) (y : Bdl Y) (oK : On Sᶜ K) (oB : On S B) (oY : On S Y) :
    excMod J ((K ⊔ B).pow ι) ((K ⊔ Y).pow ι) = Nat.card ι * ((1 - rk K) * excMod J B Y) := by
  have ind {B : L.Sub Unit} (o : On S B) : Indep K B := Indep.symm ⟨S, o, oK⟩
  have e : sheaf ((K ⊔ B).pow ι) ⊔ sheaf ((K ⊔ Y).pow ι) = sheaf (K.pow ι) ⊔ (sheaf B ⊔ sheaf Y).pow ι := by
    rw [sheaf_pow (Bdl.sup k b), sheaf_pow (Bdl.sup k y), sheaf_pow k, Cross.sheaf_sup_indep (ind oB) k b, Cross.sheaf_sup_indep (ind oY) k y, ← pow_sup, ← pow_sup,
      ← sup_sup_distrib_left]
  rw [excMod_eq i p b y, excMod_eq i p (by in_class) (by in_class), e,
    Boxes.lenMod_sup_pow i p (by in_class) ⟨S, Class.sup _ (lies_sheaf oB) (lies_sheaf oY), lies_sheaf (by in_class)⟩]
  simp only [exc, top_sup_eq, rk_top, rk_pow, (ind oY).rk_sup]; ring

theorem excMod_sup_indep (i : Integrable J) (p : 0 ≤ᵐ[volume] J) {K B Y : L.Sub Unit} {S} (k : Bdl K) (b : Bdl B) (y : Bdl Y) (oK : On Sᶜ K) (oB : On S B) (oY : On S Y) :
    excMod J (K ⊔ B) (K ⊔ Y) = (1 - rk K) * excMod J B Y := by
  simpa using excMod_sup_pow (ι := Unit) i p k b y oK oB oY

theorem rk_sup_le_generic {y : c.Point} (f : y.Fine) {X N : L.Sub ι} (x : y.Dom X) (n : c.C N) : rk (N ⊔ y X) ≤ rk (N ⊔ X) := by
  obtain ⟨v, u, -⟩ := f.exists_place (.of_forall fun _ => trivial)
  have e := (Curve.Point.pure_of_unit u).val_tr (y.offset v)⁻¹ x
  rw [inv_mul_cancel, c.tr_one] at e
  rw [← c.rk_tr (y.offset v)⁻¹ (N ⊔ X), PHom.map_sup _ (c.alg_of_const n) (y.alg x), c.tr_const n, ← (val v).rk_eq, ← (val v).rk_eq (N ⊔ _),
    Places.val_sup v (c.C.neutral n) (y.neutral X), ← e]
  exact rk_mono ((val v).sup_le _ _)

theorem exists_compl (rich : (consts c).Rich) {X N : L.Sub ι} (x : c.Alg X) (n : c.C N) : ∃ C ≤ N, c.C C ∧ C ⊓ X = ⊥ ∧ rk C = exc N X := by
  obtain ⟨y, f, d, d'⟩ := (Curve.fine.and ((c.eventually_dom x).and (c.eventually_dom (c.alg_of_const n)))).exists
  obtain ⟨C, k, le, bot, -, r⟩ := rich.exists_compl_in (rich.swaps_iff_le_exchangeable.1 rich.swaps (y.const X)) n
  have l := rk_sup_le_generic f d k
  have s := rk_sup_add_inf C (y X)
  rw [inf_comm, bot, rk_bot, show rk (y X) = _ from y.emb.rk_eq d] at s
  exact ⟨C, le, k, (eq_of_le_of_rk_le bot_le (by rw [rk_bot]; linarith [rk_sup_add_inf C X])).symm, by rw [r, ← y.emb.exc_apply_apply d' d, y.map_const n]⟩

theorem exists_presentation (rich : (consts c).Rich) (r : c.Regular J) (e : 0 < ε) : ∃ B X : L.Sub Unit, (c.Alg B ∧ Bdl B) ∧ c.C X ∧ rk X < 1 ∧ exc B X = 1 - rk X ∧
    excMod J B X ≤ ε * (1 - rk X) ∧ ht B - ht (B ⊓ X) ≤ ((∫ v, J v) + ε) * (1 - rk X) := by
  obtain ⟨I, mem, t⟩ := r
  obtain ⟨n, pos, len, deg⟩ := ((t.rk.eventually_const_lt one_pos).and ((t.lenMod.eventually_lt (t.rk.const_mul ε) (by simpa)).and
    (t.height.eventually_lt (t.rk.const_mul ((∫ v, J v) + ε)) (by simpa)))).exists
  obtain ⟨κ, _, Y, f, reg, b, eq⟩ := mem n
  have k : c.C (ker f : L.Sub κ) := Class.comap _ (Class.bot _)
  have sat : sat (I n) = Y.map f := by rw [← eq, Hom.map_map, sat_sheaf b]
  have ex : exc Y (ker f) = rk (Y.map f) := by rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f Y]
  rw [sat] at pos len deg
  have : Nonempty κ := (Nat.card_pos_iff.1 (Nat.cast_pos.1 (pos.trans_le ((rk_map_le ..).trans (rk_le_card _))))).1
  have le : excMod J Y (ker f) ≤ lenMod J (I n) := by
    have := lenMod_map_sub_le t.1 f (le_top (a := sheaf Y ⊔ sheaf (ker f)))
    have z : (ker f : L.Sheaf κ).map f = ⊥ := le_bot_iff.1 (Lin.Sub.map_le_iff.2 le_rfl)
    rw [Lin.Sub.map_sup, eq, show (sheaf (ker f : L.Sub κ)).map f = ⊥ by simpa using z, sup_bot_eq, lenMod_top t.2, ← sheaf_top, ← sheaf_map f (Class.top _),
      lenMod_sheaf t.2 (by in_class)] at this
    have r := rk_exact f (⊤ : L.Sub κ)
    rw [top_inf_eq, rk_top] at r
    rw [excMod_eq t.1 t.2 b (c.C.bundle_of_constant k)]; rw [← r] at this; linarith
  obtain ⟨S, cS, o⟩ := exists_on Y
  obtain ⟨Φ, p, m, oΦ⟩ := c.C.ample.exists_packing κ cS
  have i : Indep Y Φ := ⟨S, o, oΦ⟩
  have i' : Indep (ker f : L.Sub κ) Φ := ⟨S, by in_class, oΦ⟩
  have ne := c.C.neutral m
  have bB := Bdl.pack ne.1 b
  have aB := Class.pack _ (c.alg_of_const m) (c.reg_le_alg reg)
  have cX := Class.pack c.C.toClass m k
  have card : (0 : ℝ) < Nat.card κ := mod_cast Nat.card_pos
  have ex' : exc (pack Φ Y) (pack Φ (ker f)) = rk (Y.map f) / Nat.card κ := by
    rw [excess_eq_rank_sub_rank_inf₂, ← p.packs.pack_inf, p.rk_pack i, p.rk_pack ⟨S, by in_class, oΦ⟩, ← sub_div, ← excess_eq_rank_sub_rank_inf₂, ex]
  obtain ⟨C, -, cC, bot, r⟩ := exists_compl rich (Class.sup _ aB (c.alg_of_const cX)) (Class.top _)
  have inf : pack Φ Y ⊓ (pack Φ (ker f) ⊔ C) = pack Φ Y ⊓ pack Φ (ker f) := by
    conv_rhs => rw [← sup_bot_eq (pack Φ (ker f)), ← bot, ← sup_inf_assoc_of_le _ le_sup_right, inf_comm (_ ⊔ C), ← inf_assoc, inf_sup_self]
  have rX : 1 - rk (pack Φ (ker f) ⊔ C) = rk (Y.map f) / Nat.card κ := by
    have := rk_sup_add_inf (pack Φ (ker f)) C
    rw [inf_comm, le_bot_iff.1 ((inf_le_inf_left C le_sup_right).trans bot.le), rk_bot, r] at this
    simp only [← ex', exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one] at this ⊢; linarith
  refine ⟨_, _, ⟨aB, bB⟩, Class.sup _ cX cC, sub_pos.1 (rX ▸ div_pos pos card), by rw [excess_eq_rank_sub_rank_inf₂, inf, ← excess_eq_rank_sub_rank_inf₂, ex', rX], ?_, ?_⟩
  · grw [excMod_mono t.1 t.2 le_rfl le_sup_left, rX, ← mul_div_assoc, ← len, ← le]
    simp only [excMod, excessUpToDepth, Crossings.excAt_pack p ne b (c.C.bundle_of_constant k) i i', integral_div, le_refl]
  · grw [inf, ← p.packs.pack_inf, p.ht_pack ne b i, p.ht_pack ne (Bdl.inf b (c.C.bundle_of_constant k)) ⟨S, by in_class, oΦ⟩, ← sub_div, ← height_map_sheaf f b, eq, deg, rX,
      mul_div_assoc]

theorem eventually_vanishes (rich : (consts c).Rich) (reg : c.Regular J) (e : 0 < η) : ∀ᶠ F in Cross.wide c.square, ∀ᶠ α in c.square.thin,
    F.width * excMod J (F.van ⟨J, reg⟩) (F.K α) ≤ η * mass α := by
  have i := reg.integrable; have n := reg.nonneg
  let j : c.square.Div := ⟨J, reg⟩
  obtain ⟨d, deg, d0⟩ : ∃ d, c.square.degree j = d ∧ 0 ≤ d := ⟨_, rfl, c.square.degree_nonneg j⟩
  have int : ∫ v, J v = d := deg
  obtain ⟨w, big⟩ := exists_nat_ge (d + 1)
  have w0 : (0 : ℝ) < w := by linarith
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt e (7 + d + 4 * w)
  obtain ⟨B, X, ⟨aB, bB⟩, cX, lt, onto, len, height⟩ := exists_presentation rich reg ε0
  change c.square.Const X at cX; change c.square.Alg B at aB
  have bX := c.square.subbundle_of_const cX
  obtain ⟨r, er, r0⟩ : ∃ r, 1 - rk X = r ∧ 0 < r := ⟨_, rfl, sub_pos.2 lt⟩
  rw [er] at onto len height
  obtain ⟨W, h⟩ := ((tendsto_h1 (isSubbundlePair_bot (Bdl.inf bB bX))).eventually_le_const (mul_pos ε0 r0)).exists_forall_of_atTop
  filter_upwards [Cross.wide_gt W, Cross.wide_gt (d + 1), Cross.wide_off B, Cross.wide_off X] with F l wide oB oX
  have W0 := F.width_pos
  obtain ⟨M, cM, inB, inV, dim⟩ : ∃ M, c.square.Const M ∧ M ≤ F.Γ B ∧ M ≤ X ⊔ F.van j ∧ (F.width - d - 3 * ε) * r ≤ F.width * exc M X := by
    refine ⟨F.Γ B ⊓ (X ⊔ F.van j), by member, inf_le_left, inf_le_right, ?_⟩
    have a := F.excess_le_length (by member) bB oB cX oX 0 j
    have b := F.rk_Γ (B ⊓ X); have b' := F.rk_Γ B
    rw [F.van_zero, inf_top_eq, zero_add, excess_eq_rank_sub_rank_inf₂] at a
    rw [F.Γ_inf, F.Γ_eq X] at b; rw [Cross.h0_eq] at b b'; rw [excess_eq_rank_sub_rank_inf₂] at onto
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (le_sup_left (a := X))]
    linarith [a.trans len, h _ l.le, h1_nonneg (isSubbundlePair_bot bB) F.width, congrArg (F.width * ·) onto, congrArg (· * r) int]
  obtain ⟨δ, δ0, values⟩ := F.values aB oB (ε * r / F.width) (by positivity)
  obtain ⟨S, cS, oM, oS⟩ := Site.exists_large ((eventually_on M).and (eventually_on X))
  obtain ⟨H, eH, dis⟩ := c.square.exists_factor_eq (F.countable.union cS) (Nat.cast_pos.1 w0)
  obtain ⟨dis, dS⟩ := Set.disjoint_union_left.1 dis
  replace oM := On.mono oM dS.subset_compl_right; replace oS := On.mono oS dS.subset_compl_right
  filter_upwards [c.square.eventually_diagonal δ0, c.square.eventually_diagonal ε0, c.square.eventually_mass_le ε0, c.square.eventually_mass_le one_pos] with α thin a μ μ1
  have μ0 := a.mass_pos; have p := a.fin.profile; have bK := F.bundle_kernel_of_finite a.fin
  have rK := F.rk_K p; have rV := F.rk_van j
  rw [deg] at rV; rw [max_eq_left (by linarith)] at rK rV
  have good : F.width * excMod J M (F.K α ⊔ X) ≤ ε * r * mass α * (1 + d) := by
    grw [excMod_le i n M (F.K α ⊔ X) (F.K α ⊔ B) (F.K α ⊔ X), int, excess_self₃, inB, values α thin.thin,
      excMod_sup_indep (S := F.sitesᶜ) i n bK bB bX (by simpa using F.on_K α) oB oX, show 1 - rk (F.K α) = mass α / F.width by field_simp; linarith, len]
    exact le_of_eq (by field_simp; ring)
  have share : mass α * r * (1 - 4 * ε) ≤ F.width * exc M (F.K α ⊔ X) := by
    have := mass_mul_excess_le (d := F.width - d) F p cM cX oX (by linarith) fun A q l => by
      have z := F.rk_van_K j q le_rfl
      rw [F.T_width, inf_top_eq, deg, max_eq_right (by linarith), mul_eq_zero_iff_left W0.ne', rk_eq_zero] at z
      grw [inV, sup_comm X, ← inf_sup_indep F.indep F.indep, z, bot_sup_eq]
    refine le_of_mul_le_mul_left ?_ (show 0 < F.width - d + mass α by linarith)
    linarith [mul_le_mul_of_nonneg_left this W0.le, mul_le_mul_of_nonneg_left dim μ0.le, mul_le_mul_of_nonneg_left μ (mul_pos μ0 r0).le,
      mul_le_mul_of_nonneg_left (show 1 ≤ F.width - d + mass α by linarith) (show 0 ≤ mass α * r * ε by positivity)]
  have Γ : H.Γ (F.K α ⊔ X) = X ⊔ H.Γ (F.K α) := by rw [sup_comm, H.Γ_sup_const F.indep']
  have low : mass α * exc M X + (w - mass α) * exc M (F.K α ⊔ X) ≤ w * exc M (X ⊔ H.Γ (F.K α)) := by
    have k := h0_le_add (isSubbundlePair_bot (Bdl.inf (c.square.subbundle_of_const cM) (Bdl.sup bK bX))) (show mass α ≤ H.width by linarith)
    have z := H.rk_Γ_T (F.K α) (show mass α ≤ H.width by linarith)
    rw [← congrArg (h0 ⊥ (F.K α)) a.comass, F.h0_K_comass a.fin.isOpen, mul_eq_zero_iff_left H.width_pos.ne', rk_eq_zero] at z
    rw [← H.rk_Γ _, ← H.rk_Γ_T _ (by linarith), H.Γ_inf, H.Γ_eq M, Γ] at k
    have le : M ⊓ (X ⊔ H.Γ (F.K α)) ⊓ H.T (mass α) ≤ M ⊓ X ⊓ H.T (mass α) := by
      refine le_inf (le_inf (by order) ?_) inf_le_right
      have := inf_sup_indep (X := H.Γ (F.K α)) (Y := H.T (mass α)) (Q := X) ⟨F.sites ∪ H.sites, by member, by rw [Set.compl_union]; exact On.inter oX oS⟩ H.indep
      rw [z, bot_sup_eq] at this; exact le_trans (by order) this.ge
    have t := H.rk_T (show mass α ≤ H.width by linarith)
    grw [le, (H.indep' (A := M ⊓ X) (B := H.T (mass α))).rk_inf, mul_left_comm, t, max_eq_left μ0.le, eH] at k
    · simp only [excess_eq_rank_sub_rank_inf₂, rk_bot] at k ⊢; linarith
    exact H.width_pos.le
  have up : F.width * (w * exc (F.van j) (H.Γ (F.K α))) ≤ mass α * (F.width - d + w + ε) := by
    have k := F.h0_van_K j a.fin.isOpen le_rfl H.width
    rw [F.T_width, inf_top_eq, ← H.rk_Γ _, H.Γ_inf, H.Γ_eq (F.van j), deg, eH] at k
    have := a.fin.le_V (w := F.width - d) (w' := w) (by linarith) (by linarith [a.comass])
    rw [a.comass] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith [a.E_le, congrArg ((w : ℝ) * ·) rV, sq_nonneg (mass α)]
  have one : F.width * h1 ⊥ (F.K α) (w - d) ≤ ε * mass α := by
    have k := F.h0_K a.fin.isOpen (w - d); have v := Square.V_le (C := c.square) a.fin.isOpen F.width (w - d); have b := (F.bundle_kernel_inf_truncation a.fin le_rfl).2
    rw [Cross.h0_eq] at k
    rw [a.comass, max_eq_left (by linarith), max_eq_left (by linarith)] at v
    rw [F.T_width, inf_top_eq, a.comass, max_eq_left (by linarith)] at b
    linarith [a.E_le, congrArg (((w : ℝ) - d) * ·) rK]
  have x : excMod J (F.K α) (F.van j) ≤ _ := H.length_le_excess (B := F.K α) (X := F.van j) (by member) bK (by member) (by member) (by member) j
  have y : _ ≤ excMod J (F.K α ⊔ X) M := H.excess_le_length (B := F.K α ⊔ X) (by member) (Bdl.sup bK bX) (by member) cM oM 0 j
  have swap {U V : L.Sub Unit} (u : Bdl U) (v : Bdl V) : excMod J U V = excMod J V U + (rk U - rk V) * d := by
    rw [excMod_eq i n u v, excMod_eq i n v u, sup_comm, int]; ring
  rw [deg, swap bK (by member), eH] at x
  rw [H.van_zero, inf_top_eq, zero_add, Γ, swap (Bdl.sup bK bX) (c.square.subbundle_of_const cM), eH] at y
  have t := H.rk_van j
  rw [deg, eH, max_eq_left (by linarith)] at t
  have sup {Y : L.Sub Unit} (o : On (F.sites ∪ H.sites) Y) : rk (X ⊔ Y) = 1 - r * (1 - rk Y) := by
    rw [(Indep.symm ⟨_, o, by rw [Set.compl_union]; exact On.inter oX oS⟩ : Indep X Y).rk_sup, er]
  have sub := excess_sup_right_le (X ⊔ (F.van j ⊔ H.Γ (F.K α))) (M ⊔ (X ⊔ H.Γ (F.K α))) (H.van j)
  rw [excess_of_ge₂ (by order), excess_of_ge₂ (by order), sup_assoc X, sup (by member), sup (by member)] at sub
  rw [exc, (H.indep' (A := F.van j) (B := H.van j)).rk_sup, ← sup_assoc, sup_comm (H.Γ _)] at x
  rw [exc, (H.indep' (A := M) (B := H.van j)).rk_sup, ← sup_assoc, sup_comm _ M] at y
  have rY := sup (Y := F.K α) (by member); have rΓ := sup (Y := H.Γ (F.K α)) (by member)
  rw [sup_comm] at rY; rw [rY] at y
  have key : r * excMod J (F.van j) (F.K α) ≤ excMod J M (F.K α ⊔ X) + r * h1 ⊥ (F.K α) (w - d) + r * (w * exc (F.van j) (H.Γ (F.K α))) -
      w * exc M (X ⊔ H.Γ (F.K α)) := by
    rw [exc, exc, rΓ]
    linarith [mul_le_mul_of_nonneg_left x r0.le, mul_le_mul_of_nonneg_left sub w0.le, congrArg (· * (r * (1 - rk (F.van j)) - (1 - rk M))) t]
  refine le_of_mul_le_mul_left ?_ r0
  linarith [mul_le_mul_of_nonneg_left key W0.le, mul_le_mul_of_nonneg_left low W0.le, mul_le_mul_of_nonneg_left up r0.le, mul_le_mul_of_nonneg_left one r0.le,
    mul_le_mul_of_nonneg_left dim μ0.le, mul_le_mul_of_nonneg_left share (show 0 ≤ w - mass α by linarith), mul_le_mul_of_nonneg_left small.le (mul_pos r0 μ0).le,
    mul_le_mul_of_nonneg_left μ (mul_pos r0 μ0).le, show 0 ≤ mass α ^ 2 * r * ε by positivity]

end FormsAsCovers.Cover.Eqns
