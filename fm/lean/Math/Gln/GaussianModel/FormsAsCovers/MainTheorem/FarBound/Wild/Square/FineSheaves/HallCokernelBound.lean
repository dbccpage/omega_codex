import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.FarInvertibleCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductFreeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.DeepModules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix Robustness.Values
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Summit.Near (EvenSiteBaseChange Clears Fits eventually_clears eventually_unit clearing_neBot)
open Weak (Rows ample)
open Products.Rough (ex dm ex_map ex_mono dim_submodule_mono ex_triangle ex_nonneg ex_map_le ex_comap_le)
open Summit.Model (limitMatrix tendsto_limitMatrix)
open Summit.Model.Over (mem_step)
open Submodule (span subset_span span_le)
open Set (range)

variable {P ι : Type} [Fintype ι] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (𝕋 : EvenSiteBaseChange Y) {a b e g h u v : Deg H} {δ r ε : ℝ}

local notation "𝕂" => 𝕋.base.C

variable {𝕋} {A : Space H 𝕋}

variable (A) in
theorem exists_shift {s : ι → Y.Ring} (m : ∀ i, s i ∈ Y.all.sec ↑(b - a)) (c : ι → 𝕂) {T : Set Site} (cT : T.Countable) : ∃ (g : 𝔖) (f : 𝕂 →+* 𝕂), Function.Injective f ∧
    (∀ x, Lies T x → f x = od x) ∧ ∀ i, f (ev (g • c i)) = ev (c i) ∧ ∀ x y, f (A.R.act a b (g • s i) x y) = A.moved.R.act a b (s i) x y := by
  obtain ⟨S, cS, l⟩ := exists_lies (s, c)
  rw [lies_prod] at l
  obtain ⟨g, dis⟩ := Site.exists_disjoint cS (cT.preimage even.injective)
  have key {x y} (h : odd x = lift ((spare g).symm y)) : x = y := by
    obtain ⟨y, rfl⟩ := (spare g).surjective y
    rw [Equiv.symm_apply_apply] at h
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd y
    exacts [(disjoint_halves.ne_of_mem ⟨t, rfl⟩ ⟨x, rfl⟩ (by simpa using h.symm)).elim, by simpa using h]
  let f : Site ↪ Site := ⟨fun x => open Classical in if x ∈ T then odd x else lift ((spare g).symm x), fun x y h => by
    dsimp only at h; split_ifs at h
    exacts [odd.injective h, key h, (key h.symm).symm, (spare g).symm.injective (lift.injective h)]⟩
  have new {x : 𝕂} (l : Lies (range odd ∪ even '' S) x) : move f (spare g • x) = move lift x := move_smul_eq l <| by
    rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩) <;> simp only [f, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
    exacts [by simp, ite_eq_right fun h => Set.disjoint_right.1 dis ⟨t, m, rfl⟩ (by simpa using h)]
  refine ⟨g, moveHom f, move_injective f, fun x t => by simpa using! move_smul_eq (J := f) (J' := odd) (g := 1) t fun _ m => ite_eq_left m, fun i => ⟨?_, fun x y => ?_⟩⟩
  · rw [show ev (g • c i) = spare g • ev (c i) from (Halves.Loom.smul_moveHom (J := even) (J' := even) (by simp) _).symm]
    exact (new ((lies_move even (l.2.apply i)).mono Set.subset_union_right)).trans (lift_ev _)
  rw [A.smul g (m i)]; exact new (A.lies (m i) (l.1.apply i) x y)

variable (A) in
def GivesLengthAfterMatrix (a b v : Deg H) (T : Matrix (Fin (A.n b)) (Fin (A.n b)) 𝕂) (δ ω D : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄ ⦃N : ℕ⦄ ⦃Λ ρ : ℝ⦄,
  (∀ i, s i ∈ Y.all.sec v) → 0 < N → 0 < Λ → N * D < Λ * ρ → ∃ ξ : Fin (A.n a) → 𝕂, (∀ i, Lies (range odd) (ξ i)) ∧ op (od (corner 𝕂 N)) • ξ = ξ ∧
    (1 - δ ≤ excess Y.C Λ (range (Y.fn <| s ·)) ∅ - ρ → ω ≤ dm ((Free.comb (C := 𝕂) fun i => A.moved.R.act a b (s i) *ᵥ ξ).range.map (Mx.lin T)))

variable (𝕋) in
theorem rk_corner {n} (c : 𝕂) (Q : Matrix (Fin n) (Fin n) 𝕂) : Mx.rk (op (ev c) • Q.map od) ≤ ‖c‖ * Mx.rk Q := by
  let _ : Consts 𝕂 𝕂 := ⟨.id _⟩
  have : Serves 𝕂 𝕂 := ⟨fun g T x a b => (Serves.out (K := 𝕂) g T (emb 𝕂 𝕋.base.Fn <| x ·) a b).imp fun θ => .imp_right <| .imp_right fun e n =>
    (emb 𝕂 𝕋.base.Fn).injective (by simpa using! e n)⟩
  simpa only [Weak.Action.rk_map] using Halves.rk_smul_odd 𝕂 c Q

theorem Fills.moved {V T} (f : Fills (𝕋 := 𝕋) (Mx.lin <| A.R.act a b ·) v ⊤ (A.whole b) V (.ofReal r)) (r0 : 0 ≤ r) (l : v.1 ≤ ↑(b - a)) (ker : V ≤ Mx.ker T) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (A.n a) → 𝕂), ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄ ⦃c : ι → 𝕂⦄, (∀ i, s i ∈ Y.all.sec v) →
      IsUnit (∑ i, 𝕋.change.hom (Y.fn (s i)) * emb 𝕂 _ (c i)) → ex (A.whole b) (Mx.ker T) ≤
        r + dm (span 𝕂ᵐᵒᵖ (range fun j => ∑ i, op (ev (c i)) • (T : Matrix (Fin (A.n b)) _ _).map od *ᵥ A.moved.R.act a b (s i) *ᵥ od ∘ w j)) := by
  obtain ⟨w, fin, -, S, cS, f⟩ := f
  have := fin.fintype
  refine ⟨w, this, (·.1), fun ι _ s c m unit => ?_⟩
  obtain ⟨S', cS', lies⟩ := exists_lies (fun j : w => j.1, fun i j => T i j)
  rw [lies_prod] at lies
  obtain ⟨g, φ, inj, old, new⟩ := exists_shift A (Y.sec_le l <| m ·) c (cS.union cS')
  replace f := f (s := (g • s ·)) (c := (g • c ·)) ⟨fun i => Y.hasSwaps.copy g (m i), by
    convert unit.map (MulSemiringAction.toRingHom 𝔖 _ g) using 1
    simp only [MulSemiringAction.toRingHom_apply, Finset.smul_sum, smul_mul', ← map_smul, show ∀ s, g • Y.fn s = Y.fn (g • s) from fun _ => UltraPower.smul_mk ..],
    fun x t i => inj (by rw [_root_.map_mul, _root_.map_mul, (new i).1, old x (t.mono Set.subset_union_left)]; exact commute_evenEmbedding_oddEmbedding ..)⟩
  refine (ex_triangle ..).trans (add_le_add (ENNReal.toReal_le_of_le_ofReal r0 f) ((ex_mono (sup_le_sup_left ker _) le_rfl).trans_eq ((Rk.real_sup_self ..).trans
    ((ex_map (Mx.lin T) _ ⊥).symm.trans ((dim_grow_of_fg φ ((Submodule.fg_span (fin.image _)).map _)).symm.trans ?_)))))
  rw [Submodule.map_span, grow_span, Set.image_eq_range _ w, ← Set.range_comp, ← Set.range_comp]
  refine congrArg (fun z => dm (span 𝕂ᵐᵒᵖ (range z))) (funext₂ fun j x => ?_)
  simp only [Function.comp_apply, map_sum, map_smul]
  simp [push, -mulVec_mulVec, mulVec, dotProduct, new, fun x => old _ (((lies.1.apply j).apply x).mono Set.subset_union_right),
    fun x y => old (T x y) (((lies.2.apply x).apply y).mono Set.subset_union_right)]

theorem Fills.hall_cokernel_of_fills {V T D} (f : Fills (𝕋 := 𝕋) (Mx.lin <| A.R.act a b ·) v ⊤ (A.whole b) V (.ofReal r)) (r0 : 0 ≤ r) (v0 : 0 ≤ v.1) (l : v.1 ≤ ↑(b - a)) (ker : V ≤ Mx.ker T)
    (le : ex (A.whole b) (Mx.ker T) ≤ D) (pos : 0 < ε) : GivesLengthAfterMatrix A a b v (Matrix.map T od) δ (ex (A.whole b) (Mx.ker T) - (r + (δ * D + ε))) D := fun ι _ s N Λ ρ m N0 Λ0 lt => by
  obtain ⟨κ, _, w, f⟩ := f.moved r0 l ker
  have D0 := (ex_nonneg ..).trans le
  have one : A.moved.R.act b b 1 = (A.R.act b b 1).map od := Matrix.ext fun _ _ => lift_of_odd (A.toAction.odd_one (A.R.one b) ..)
  have inside {s} (m : s ∈ Y.all.sec v) x : (T * A.R.act b b 1).map od *ᵥ A.moved.R.act a b s *ᵥ x = T.map od *ᵥ A.moved.R.act a b s *ᵥ x := by
    rw [Matrix.map_mul, ← one, ← mulVec_mulVec, mulVec_mulVec _ (A.moved.R.act b b 1), Rows.one_mul _ (Y.sec_le l m)]
  have short : Mx.rk (T * A.R.act b b 1) ≤ D := by rw [← dim_img_eq_rank, Mx.img_mul]; exact (ex_map ..).trans_le le
  obtain ⟨Z, y, few, gen⟩ := exists_gen (fun i j => T.map od *ᵥ A.moved.R.act a b (s i) *ᵥ od ∘ w j) N0 (ENNReal.ofReal_pos.2 pos).ne'
    (V := Mx.img ((T * A.R.act b b 1).map od)) fun i j => ⟨_, inside (m i) _⟩
  refine ⟨fun x => od ((∑ j, w j x * y j) * corner 𝕂 N), fun _ => lies_range_odd_oddEmbedding _,
    funext fun _ => by simp only [Pi.smul_apply, op_smul_eq_mul, ← _root_.map_mul, mul_assoc, corner_spec.1], fun big => ?_⟩
  obtain ⟨c, mem, large⟩ := Halves.exists_large 𝕋 (s := (Y.fn <| s ·)) (ρ := ρ) Λ0 <| few.trans_lt <| by
    rw [Mx.Rk_img, Weak.Action.rk_map, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul N.cast_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt.trans_le' (by positivity))).2 ((mul_le_mul_of_nonneg_left short N.cast_nonneg).trans_lt lt)
  set x := ∑ i, 𝕋.change.hom (Y.fn (s i)) * emb 𝕂 _ (c i) with hx
  obtain ⟨z, -, rank⟩ := exists_idempotent 𝕂 (sub_nonneg.2 (rank_le_one x)) (sub_le_self _ (norm_nonneg _))
  obtain ⟨α, β, unit⟩ := Halves.exists_add 𝕂 (x := x) (y := emb 𝕂 _ z) (by simp [rank])
  replace f := f (ι := Option ι) (s := (·.elim 1 s)) (c := (·.elim (α * z * β) c)) (Option.rec (Y.all.one v0) m) (isUnit_iff_rank.2 (by
    simpa [Fintype.sum_option, rank, ← hx, add_comm x] using unit))
  replace gen := ENNReal.toReal_le_add (gen c mem) (Rk.ne_top _ _) ENNReal.ofReal_ne_top
  have tiny : ‖α * z * β‖ ≤ δ := (rank_mul_le_mid ..).trans (by linarith only [rank, big, large])
  rw [ENNReal.toReal_ofReal pos.le] at gen
  rw [sub_le_iff_le_add, add_left_comm, add_left_comm _ (δ * D)]
  refine f.trans (add_le_add le_rfl ((ex_triangle ..).trans (add_le_add ?_ (gen.trans_eq (congrArg (dm · + ε) ?_)))))
  · refine le_trans ?_ ((rk_corner 𝕋 _ _).trans (mul_le_mul tiny short (Mx.rk_nonneg _) ((norm_nonneg _).trans tiny)))
    refine le_trans (ex_mono (span_le.2 (Set.range_subset_iff.2 fun j => ?_)) le_rfl) ((Rk.real_sup_self ..).trans_le ((ex_mono le_rfl bot_le).trans_eq (dim_img_eq_rank _)))
    rw [Fintype.sum_option]
    refine Submodule.add_mem_sup ⟨od ∘ (A.R.act a b 1 *ᵥ w j), ?_⟩ (subset_span ⟨j, Free.comb_apply ..⟩)
    dsimp only [Option.elim]
    rw [← inside (Y.all.one v0), show A.moved.R.act a b 1 *ᵥ od ∘ w j = od ∘ (A.R.act a b 1 *ᵥ w j) from funext fun _ => .trans
      (by rw [show A.moved.R.act a b 1 = (A.R.act a b 1).map od from Matrix.ext fun _ _ => lift_of_odd (A.toAction.odd_one (Y.all.one (v0.trans l)) ..)])
      (RingHom.map_mulVec od ..).symm]
    exact Near.EvenSiteBaseChange.op_smul_mulVec ((T * A.R.act b b 1).map od) fun i => commute_evenEmbedding_oddEmbedding (α * z * β) ((A.R.act a b 1 *ᵥ w j) i)
  rw [Free.range_comb, Submodule.map_span, ← Set.range_comp]
  refine congrArg (fun z => span 𝕂ᵐᵒᵖ (range z)) (funext fun i => ?_)
  rw [show (fun x => od ((∑ j, w j x * y j) * corner 𝕂 N)) = ∑ j, op (od (y j * corner 𝕂 N)) • (od ∘ w j) by ext; simp [Finset.sum_mul, mul_assoc]]
  simp only [Function.comp_apply, ← Mx.lin_apply, map_sum, map_smul, Free.comb_apply]

theorem Rk_rows (pos : 0 < r) (c : IsConvex u.1) : Rk (Free.rows Y pos u) ⊥ = .ofReal (r * X.vol u) := (Rk.top_bot_subtype _).symm.trans
  ((ENNReal.ofReal_toReal ((Free.isPlain (Y := Y) (pos := pos)).isOver u).finite).symm.trans (congrArg _ (Free.dim_module c)))

theorem Rk_rows_smul (pos : 0 < r) (c : IsConvex u.1) (k : IsConvex (u - g).1) {s} (m : s ∈ Y.flat.all.sec g) (unit : IsUnit s) :
    Rk (Free.rows Y pos u) ((Free.rows Y pos ↑(u - g)).map (Free.times pos (Y.flat.fn s))) + .ofReal (r * X.vol ↑(u - g)) = .ofReal (r * X.vol u) := by
  rw [← Rk_rows (Y := Y) pos c, ← Rk_rows (Y := Y) pos k, ← Rk.map_eq (f := Free.times pos (Y.flat.fn s)) (fun _ _ => (unit.map Y.flat.fn).smul_left_cancel.1) (Free.rows Y pos ↑(u - g)) ⊥,
    Submodule.map_bot]
  exact Rk.add_of_le (Submodule.map_le_iff_le_comap.2 fun _ i => by simpa using Free.smul_mem_rows m i) bot_le

theorem Rk_fwd_le {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (Z : Submodule Kᵐᵒᵖ (V × W)) (U U') :
    Rk (fwd Z U) (fwd Z U') ≤ Rk U U' := by
  have this (U) : fwd Z U = (Z ⊓ Submodule.comap (.fst ..) U).map (.snd _ V W) := by ext; simp [mem_fwd, and_comm]
  grw [this, this, Rk.map_le, Rk.inf_inf, Rk.eq_zero le_rfl, zero_add, Rk.comap_le]

variable [big : Fact (X.IsBig H)]

set_option maxHeartbeats 800000 in
theorem GivesLengthAfterMatrix.le_rk {T ω D s} (hall_cokernel_of_fills : GivesLengthAfterMatrix A a b v T δ ω D) (good : ample H a) (l : v.1 ≤ ↑(b - a)) (cu : IsConvex (u - g).1) (cg : IsConvex g.1) (fits : Fits u.1 v)
    (low : ample H (b - g)) (vol : 0 < X.vol u) (pos : 0 < r) (small : D / (r * X.vol u) < δ) (m : s ∈ 𝕋.base.flat.all.sec g) (unit : IsUnit s) :
    ω ≤ Mx.rk ((limitMatrix fun _ => T).map regroupRingHom * A.rows.act (b - g) b s) + (r * X.vol u - r * X.vol ↑(u - g)) := by
  have := clearing_neBot (Y := Y) big.out
  have cv : IsConvex u.1 := sub_add_cancel u g ▸ Divisors.add_mem cu cg
  obtain ⟨σ, cl, cl', inv⟩ := ((eventually_clears H cv).and ((eventually_clears H cu).and (eventually_unit (Y := Y) H))).exists
  obtain ⟨Q, y, β, near, null, k⟩ := cl.exists_terms big.out fits
  let _ (q) := (Free.finite_pad Y Q q).fintype
  obtain ⟨ρ, lt, small⟩ := exists_between small
  have κ0 q : (0 : ℝ) < Free.κ Y pos q := mod_cast Free.κ_pos Y pos q
  choose ξ odd tiny large using fun q => hall_cokernel_of_fills (ρ := ρ) (k q · |>.1) (Free.κ_pos Y pos q) (mul_pos (κ0 q) (mul_pos pos vol))
    ((mul_lt_mul_of_pos_left ((div_lt_iff₀' (mul_pos pos vol)).1 lt) (κ0 q)).trans_eq (mul_assoc ..).symm)
  choose W img using fun q => Mx.exists_eq_img (Submodule.fg_range (Free.comb (C := 𝕂) fun i => A.moved.R.act a b (β q i) *ᵥ ξ q))
  let t : A.ready.Seed := ⟨a, good, r, pos, ξ, odd, tiny⟩
  have first : ω ≤ Mx.rk (limitMatrix (fun _ => T) * limitMatrix W) := by
    have lim := ((Free.isStable_odd_image₂ Y pos near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add null)).sub_const ρ
    rw [div_self (by positivity), min_self, isUnit_iff_rank.1 inv] at lim
    rw [← Summit.Model.limitMatrix_mul₂]
    refine ge_of_tendsto (tendsto_limitMatrix _) ((lim.eventually_const_le (u := 1 - δ) (by simpa)).mono fun q le => ?_)
    have := Free.excess_le_of_dvd (K := Y.C) (k q · |>.2.2) (Free.κ Y pos q * (r * X.vol u))
    rw [← Set.image_eq_range od, norm_hom od, norm_hom od] at this
    rw [← dim_img_eq_rank, Mx.img_mul, ← img]
    exact large q (by linarith only [le, this])
  have fit : Fits (u - g).1 (b - g - a) := fits.imp fun _ => .imp_right fun k p => by have := (k p).trans (l p); simp at this ⊢; linarith
  have fit' : Fits u.1 (b - a) := fits.imp fun _ => .imp_right (le_trans · l)
  let φ {c} := push (α := Fin (A.n c)) (MulSemiringAction.toRingHom 𝔖 𝕋.base.flat.C regroup⁻¹)
  let Z : Submodule 𝕋.base.flat.Cᵐᵒᵖ (Free.FreeAmbientModule 𝕋.base pos × (Fin (A.n b) → 𝕋.base.flat.C)) :=
    { carrier := {p | t.Sends σ b p.1 (φ p.2)}
      add_mem' p q := by simpa using Weak.Ready.Seed.Sends.add p q
      zero_mem' := by simpa using (t.exists_sends big.out cl fit' (zero_mem _)).choose_spec.smul 0
      smul_mem' x y p := (congrArg (t.Sends σ b _) (φ.map_smulₛₗ x y.2)).mpr (Weak.Ready.Seed.Sends.smul x.unop p) }
  have m' : s ∈ 𝕋.base.flat.all.sec ↑(b - (b - g)) := (sub_sub_cancel b g).symm ▸ m
  have miss := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (Rk_rows_smul pos cv cu m unit)
  rw [← ENNReal.ofReal_sub _ (ENNReal.toReal_nonneg.trans_eq (Free.dim_module (Y := Y) (pos := pos) cu))] at miss
  rw [← Weak.Action.rk_map regroupRingHom, Matrix.map_mul] at first
  rw [← dim_img_eq_rank, Mx.img_mul] at first ⊢
  rw [add_comm]
  refine first.trans ((ex_triangle ..).trans (add_le_add ((ex_map_le ..).trans (ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (mul_le_mul_of_nonneg_left
    (Robustness.Covers.vol_le X cu ((sub_sub_cancel u g).symm ▸ cg)) pos.le)) ((Rk.mono (Mx.img_le.2 fun j => ?_) fun w i => ?_).trans ((Rk_fwd_le Z ..).trans miss.le)))) le_rfl))
  · choose c e using fun q => (img q).ge (Mx.col_mem (W q) j)
    exact mem_fwd.2 ⟨_, (Free.rows_eq near).ge ⟨_, fun q => (Near.EvenSiteBaseChange.span_pad Q q).ge ⟨c q, rfl⟩, rfl⟩,
      (congrArg (t.Sends σ b _) (funext fun i => (congrArg mk₃ (funext fun q => congrFun (e q) i)).trans (inv_smul_smul regroup _).symm)).mp
        (t.sends_comb (b := b) (β := β) near null (fun q i => (k q i).imp_left (Y.sec_le l ·)) c)⟩
  obtain ⟨_, ⟨x, row, rfl⟩, sends⟩ := mem_fwd.1 i
  obtain ⟨w', old⟩ := (show Function.Surjective (@φ (b - g)) from MulAction.surjective regroup⁻¹).exists.1 (t.exists_sends big.out cl' fit row)
  have act : φ (A.rows.act (b - g) b s *ᵥ w') = (A.ready.action big.out).act (b - g) b s *ᵥ φ w' :=
    (push_mulVec ..).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => inv_smul_smul ..))
  exact ⟨w', (show Function.Injective (@φ b) from MulAction.injective regroup⁻¹) (act.trans
    (sends_eq (t := t) (x := x) big.out cu cl' low (sub_add_cancel b g ▸ (ample H).add low cg) m' (.inr ⟨fit, row⟩) old sends).symm)⟩

theorem Fills.ex_le {V s} {x D : ℝ} (f : Fills (𝕋 := 𝕋) (Mx.lin <| A.R.act a b ·) v ⊤ (A.whole b) (V b) (.ofReal r)) (r0 : 0 ≤ r)
    (keeps : A.R.Keeps V) (good : ample H a) (l : v.1 ≤ ↑(b - a)) (cv : IsConvex v.1)
    (eff : ∃ c > (0 : ℝ), c • H.1 ≤ v.1) (vol : 0 < X.vol v) (i : x ∈ Set.Icc 0 2⁻¹) (low : ample H (b - x • v)) (δ0 : 0 < δ) (D0 : 0 < D) (pos : 0 < ε)
    (le : ex (Mx.img (A.rows.act b b 1)) (A.cl V b) ≤ D) (m : s ∈ 𝕋.base.flat.all.sec ↑(x • v)) (unit : IsUnit s) :
    ex (Mx.img (A.rows.act b b 1)) (Mx.img (A.rows.act (b - x • v) b s) ⊔ A.cl V b) ≤ r + (δ * D + ε) + 4 * d * x * D / δ := by
  have cg : IsConvex (x • v).1 := Divisors.smul_mem i.1 cv
  obtain ⟨p, idem, img⟩ := Mx.saturated_iff_img.1 (saturated_iff_fg.2 (Space.fg_plus (A := A) (U := V) (a := b)))
  have ker : Mx.ker (1 - p) = A.plus V b := img ▸ le_antisymm (fun w (m : (1 - p) *ᵥ w = 0) => ⟨w, by rwa [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm] at m⟩)
    fun _ ⟨w, e⟩ => e ▸ show (1 - p) *ᵥ p *ᵥ w = 0 by simp [Matrix.sub_mul, idem]
  have same : ex (Mx.img (A.rows.act b b 1)) (A.cl V b) = ex (A.whole b) (Mx.ker (1 - p)) := by
    rw [ker, ← Space.grow_whole]; exact ex_grow _ (Submodule.fg_range _) Space.fg_plus
  have scale {y : ℝ} (z : 0 ≤ y) : X.vol ↑(y • v) = y ^ d * X.vol v := X.vol_smul cv z
  have key := (f.hall_cokernel_of_fills (δ := δ) r0 (eff.elim fun _ k => (big.out.smul k.1).nonneg.trans k.2) l
    (ker ▸ Space.le_plus keeps (Weak.isConvex_of_ample (sub_add_cancel b (x • v) ▸ (ample H).add low cg))) (same ▸ le) pos).le_rk (u := (2⁻¹ : ℝ) • v)
    (r := 2 * D / δ / (2⁻¹ ^ d * X.vol v)) good l (sub_smul 2⁻¹ x v ▸ Divisors.smul_mem (sub_nonneg.2 i.2) cv) cg (eff.elim fun c k => ⟨c / 2, half_pos k.1, fun p => by
      have := k.2 p; simp at this ⊢; linarith⟩) low (by rw [scale (by norm_num)]; positivity) (by positivity) (by rw [scale (by norm_num)]; field_simp; norm_num) m unit
  have gap : 2 * D / δ / (2⁻¹ ^ d * X.vol v) * X.vol ↑((2⁻¹ : ℝ) • v) - 2 * D / δ / (2⁻¹ ^ d * X.vol v) * X.vol ↑((2⁻¹ : ℝ) • v - x • v) ≤ 4 * d * x * D / δ := by
    grw [show (2⁻¹ : ℝ) • v - x • v = (2⁻¹ - x) • v by module, scale (by norm_num), scale (sub_nonneg.2 i.2), show 2⁻¹ - x = 2⁻¹ * (1 + -(2 * x)) by ring, mul_pow, ← one_add_mul_le_pow (by linarith [i.2])]
    exact le_of_eq (by field_simp; ring)
  have sub : Mx.img (A.rows.act (b - x • v) b s) ≤ Mx.img (A.rows.act b b 1) := A.rows.one_mul (a := b - x • v) (b := b) (s := s) (by rwa [sub_sub_cancel]) ▸ Mx.img_mul_le ..
  have top : Mx.rk ((limitMatrix fun _ => (1 - p).map od).map regroupRingHom * A.rows.act (b - x • v) b s) ≤ ex (Mx.img (A.rows.act (b - x • v) b s)) (A.cl V b) := by
    rw [← dim_img_eq_rank, Mx.img_mul]
    exact (ex_map ..).trans_le (ex_mono le_rfl ((gc_grow _).l_le fun w m => (push_mulVec (values 𝕋) (1 - p) w).symm.trans ((congrArg _ (ker.ge m)).trans (map_zero _))))
  have inside : A.cl V b ≤ Mx.img (A.rows.act b b 1) := Space.grow_whole (A := A) ▸ (gc_grow _).monotone_l Space.plus_le
  linarith only [key, gap, top, same, Products.Rough.ex_of_le inside, Products.Rough.ex_of_le (sup_le sub inside), Products.Rough.ex_eq' (Mx.img (A.rows.act (b - x • v) b s)) (A.cl V b)]

end FormsAsCovers.Summit.Far.Fine
