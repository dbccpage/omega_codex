import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LatticePresentations.RegularLatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open CategoryTheory Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology PartialClassEmbedding Transport Transport.Frame Tests.Filtration
open Robustness.Covers (IsDeep In Cvx deepModuleThinness)
open Summit.Model (dim)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H h : (convex P).Convex} {m t k r δ θ : ℝ}

local notation "𝐡" => Tests.Space.polar H

section

variable {pos : 0 < r} {N : Y.flat.Mod H} (φ : Free.module Y pos H ⟶ N.twist ((convex P).polar H)) {𝒵 : Set (P → ℝ)} {K K' n s : ℝ} {ω : ℝ → ℝ} {a c G : Deg H}

theorem gauge_nullRow_le_dim_sub_reach (le : a.1 ≤ c.1) (fin : elen (N.obj (a + 𝐡)) ≠ ∞) :
    𝔤 (Free.rows Y pos a ⊓ nullRow φ c) (nullRow φ a) ≤ .ofReal (dim N (a + 𝐡) - Model.reach N (a + 𝐡) (c + 𝐡) 1) := by
  have one : 1 ∈ Y.flat.all.sec ↑(c - a) := Y.flat.all.one (sub_nonneg.2 le)
  let v := (Model.Over.mul N (a + 𝐡) (c + 𝐡) 1).hom
  let f (a : Deg H) : Free.rows Y pos a →ₗ[Y.flat.Cᵐᵒᵖ] N.obj (a + 𝐡) := (φ.app a).hom
  have comm x : f c (Model.Over.mul (Free.module Y pos H) a c 1 x) = v (f a x) :=
    congr($(φ.comm a c (Y.flat.all.of (c - a) 1)) x).trans (by unfold v; rw [← Robustness.Covers.mul_twist]; rfl)
  calc _ ≤ 𝔤 ((v.ker.comap (f a)).map (Free.rows Y pos a).subtype) ((Submodule.comap (f a) ⊥).map (Free.rows Y pos a).subtype) := (𝔤).mono_left ?_
    _ ≤ 𝔤 v.ker ⊥ := (QuaternionForms.Gauge.map_le ..).trans (QuaternionForms.Gauge.comap_le ..)
    _ ≤ _ := ?_
  · rintro _ ⟨m, w, z, rfl⟩
    exact ⟨⟨_, m⟩, (comm _).symm.trans ((congrArg (f c) (Subtype.ext ((Free.mul_module one _).trans (by rw [map_one, one_smul]; rfl)))).trans z), rfl⟩
  rw [gauge_eq_Rk, ← ENNReal.ofReal_toReal (Model.Rk_row_ne_top fin v.ker ⊥)]
  exact ENNReal.ofReal_le_ofReal (Model.ker_eq fin).le

theorem relations_of_kills (plain : Model.Over.IsPlain N) (kills : ∀ z : Deg H, z.1 ∈ 𝒵 → 0 ≤ z.1 ∧ Model.reach N (c - z + 𝐡) (c + 𝐡) 1 = 0) :
    relations φ 𝒵 c = nullRow φ c := by
  refine sup_of_le_left (iSup_le fun z v m => ?_)
  have := plain.space
  have k := Model.eq_zero_of_reach (kills _ z.2).2
  simpa only [map_one, one_smul] using mem_nullRow φ (c := c) (a := c - z.1) (Y.flat.all.one (by simpa using (kills _ z.2).1)) ⟨v, m⟩ congr($k _)

theorem coker_le_of_ample {M : Y.flat.Mod H} (φ : M ⟶ N.twist 𝐡) (exact : IsExact (Y.flat.all.rich H) (K • 𝐡) N) (am : IsAmple (Y.flat.all.rich H) (c - a))
    (x : In K 𝐡 (a - d • (c - a) + 𝐡)) (y : In K 𝐡 (c + 𝐡)) : 𝔤 ⊤ (φ.app c).hom.range ≤ (d + 1) * 𝔤 ⊤ (φ.app a).hom.range := by
  obtain ⟨𝔸, e, -, ex⟩ := exact am
  have cast {a b} (e : a = b) (k : Function.Exact (Model.koszul 𝔸 N a) (Model.koszul 𝔸 N a)) : Function.Exact (Model.koszul 𝔸 N b) (Model.koszul 𝔸 N b) := by subst e; exact k
  have y' : In K 𝐡 (a - d • (c - a) + 𝐡 + (d + 1) • (c - a)) := y.congr
  have := Free.coker_succ_le (𝔸 := 𝔸) (g := a - d • (c - a)) φ (cast (funext fun _ => add_right_comm ..) (ex (a := a - d • (c - a) + 𝐡) ⟨x.1, x.2⟩ ⟨y'.1, y'.2⟩))
  rw [succ_nsmul, ← add_assoc, e, sub_add_cancel, add_sub_cancel] at this
  simpa only [gauge_eq_Rk] using this

set_option maxHeartbeats 800000 in
theorem free_cover_bound_of_cone {E : Y.Cx H} (deep : IsDeep 𝐡 (2 * K) ω 𝒵 N s) (small : AreSmall Y.flat 𝒵 𝐡) (wide : d * n + n + 2 ≤ K) (long : n + 1 ≤ K') (up : 0 ≤ G.1) (cv : Cvx G)
    (fine : IsFine 𝒵 (K' • (𝐡 + G)) E) (less : ∀ a b : Deg H, 0 ≤ (b - a).1 → Model.reach N a b 1 ≤ rank ((Language.Thick.coh 0 E).act a b (Y.all.of (b - a) 1)))
    (loss : ∀ a, In K 𝐡 a → dim N a + dim N (a + G) - 2 * Model.reach N a (a + G) 1 ≤ lossAt a (a + G) (Y.all.of G 1) E)
    (z : 0 < θ) (x : Cvx (a - (1 : ℝ) • 𝐡 - θ • 𝐡)) (y : Cvx (n • 𝐡 - (a + 𝐡))) (n0 : 0 ≤ n := by positivity) :
    Far.Double.equationDefect (A := Native.free Y pos) (fun a : Deg H => Free.rows Y pos a) (relations φ 𝒵) G a ≤
      .ofReal (cost d n * Transport.loss 𝐡 G (Y.all.of G 1) E) + (d + 1) * 𝔤 ⊤ (φ.app ((1 : ℝ) • 𝐡)).hom.range := by
  have dn := mul_nonneg d.cast_nonneg n0
  have p : Cvx 𝐡 := .polar
  have step : In n 𝐡 (a - (1 : ℝ) • 𝐡) := .of (x.add (p.smul z.le)).congr ((y.add p).add p).congr
  have one : In 1 𝐡 𝐡 := .of p Cvx.zero.congr
  have row : In n 𝐡 (a + 𝐡) := .of (((x.add (p.smul z.le)).add p).add p).congr y
  have eq {v} (u : Cvx v) (w : Cvx (G - v)) : relations φ 𝒵 (a + v) = nullRow φ (a + v) := relations_of_kills φ deep.plain fun z m => by
    have dom {b c} (i : In (n + 1) 𝐡 b) (e : b + v = c) : Dom (Y.all.rich H) (K' • (𝐡 + G)) c :=
      have i := i.mono p long
      have k : In K' (𝐡 + G) (b + v) := ⟨((i.1.add (cv.smul (x := K') (by linarith))).add u).congr, ((i.2.add (cv.smul (x := K' - 1) (by linarith))).add w).congr⟩
      e ▸ ⟨k.1, k.2⟩
    have i : In 1 𝐡 z := by simpa only [In, one_smul] using! And.intro (small.dom m).1 (small.dom m).2
    exact ⟨(small _ m).1, ((less _ _ (by simpa using (small _ m).1)).trans_eq (fine.lies.kills _ m _ (dom (row.add i.neg) (by abel)) _
      (dom (row.mono p (by linarith)) (by abel)) (by push_cast; abel))).antisymm Model.reach_nonneg⟩
  have le : a.1 ≤ (a + G).1 := le_add_of_nonneg_right up
  have first := eq .zero cv.congr
  rw [add_zero] at first
  rw [Far.Double.equationDefect, eq cv Cvx.zero.congr, first, sup_comm]
  refine (add_le_add (gauge_step φ le (deep.finite _)) (gauge_nullRow_le_dim_sub_reach φ le (deep.finite _))).trans ((add_right_comm ..).trans_le (add_le_add ?_ ?_))
  · rw [← ENNReal.ofReal_add (sub_nonneg.2 (Model.reach_le_right (deep.finite _))) (sub_nonneg.2 (Model.reach_le_left (deep.finite _))), add_right_comm a G]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [loss _ (row.mono p (by linarith)), cost_lossAt_le_const_mul_loss (A := Y.all.rich H) (K := n) (h := 𝐡) (a := a + 𝐡) H.2 ⟨row.1, row.2⟩ G (Y.all.of G 1) E])
  exact coker_le_of_ample φ deep.exact (Robustness.Covers.ample_of (IsAmple.polar (A := Y.all.rich H)) z x _)
    (((one.add (step.smul d.cast_nonneg).neg).add one).mono p (by linarith) |>.congr (K := 2 * K)) (row.mono p (by linarith))

end

variable (d) in
set_option maxHeartbeats 800000 in
theorem shows_relations (b n : ℕ) : ∃ C ≥ (1 : ℝ≥0), ∀ᶠ K : ℝ in atTop, ∀ {Y : X.Over} {H r} (pos : 0 < r) {ω 𝒵 s} {η : ℝ≥0} {N : Y.flat.Mod H} {χ : Grand.PolyFun (Deg H)}, letI p := (convex P).polar H
    X.IsBig H → IsLarge H.1 → Nonempty P → IsDeep p (2 * K) ω 𝒵 N s → Tendsto ω (𝓝[>] 0) (𝓝 0) → AreSmall Y.flat 𝒵 p → (∀ a, In K p a → dim N a = χ a) →
    ∀ φ : Free.module Y pos H ⟶ N.twist p, (∀ t ∈ Set.Icc 1 K, 𝔤 ⊤ (φ.app (t • p)).hom.range ≤ η) → Shows χ 𝒵 (Native.free Y pos) (Free.rows Y pos ·) (relations φ 𝒵) b n r (C * η)
      (2 * deepModuleThinness d K ω s ·) := by
  obtain ⟨B, C, main⟩ := exists_has_sub d b
  refine ⟨C + 1, le_add_self, ?_⟩
  filter_upwards [eventually_ge_atTop (d + 1 : ℝ), eventually_ge_atTop (B + n + 1 : ℝ)] with K wide far Y H r pos ω 𝒵 s η N χ big large _ deep lim small same φ onto
  have B0 := B.cast_nonneg (α := ℝ); have n0 := n.cast_nonneg (α := ℝ)
  have bot := lattice_relations φ small
  have inside {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) : In K ((convex P).polar H) (t • (convex P).polar H + (convex P).polar H) :=
    have k : Dom (Y.flat.all.rich H) (K • (convex P).polar H) (t • (convex P).polar H + (convex P).polar H) :=
      (dom_polar (s := t + 1) (by linarith) (by linarith)).congr rfl (by rw [add_smul, one_smul])
    ⟨k.1, k.2⟩
  have eq {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) := relations_eq φ (t := t) deep small (by linarith) (by linarith)
  have quot {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) :
      𝔤 (Free.rows Y pos ↑(t • (convex P).polar H)) (relations φ 𝒵 (t • (convex P).polar H)) = 𝔤 (φ.app (t • (convex P).polar H)).hom.range ⊥ := by
    rw [eq x y, QuaternionForms.Gauge.range_left, ← (𝔤).map_eq (Submodule.injective_subtype _) ⊤, Submodule.map_subtype_top]; rfl
  have total {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) : ENNReal.ofReal (χ (t • (convex P).polar H + (convex P).polar H)) =
      𝔤 (⊤ : Submodule Y.flat.Cᵐᵒᵖ (N.obj (t • (convex P).polar H + (convex P).polar H))) ⊥ :=
    same _ (inside x y) ▸ (ENNReal.ofReal_toReal (deep.finite _)).trans (gauge_eq_Rk ⊤ ⊥).symm
  have near {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) :
      𝔤 (⊤ : Submodule Y.flat.Cᵐᵒᵖ (N.obj (t • (convex P).polar H + (convex P).polar H))) ⊥ ≤ 𝔤 (φ.app (t • (convex P).polar H)).hom.range ⊥ + η :=
    ((𝔤).triangle ..).trans ((add_le_add (onto t ⟨x, by linarith⟩) le_rfl).trans_eq (add_comm ..))
  refine ⟨lattice_rows Y H pos, bot, relations_le φ small,
    fun {a} c => (gauge_rows pos a).trans (Free.dim_module (Y := Y) (pos := pos) c ▸ (ENNReal.ofReal_toReal ((Free.sheaf Y pos H).finite a)).symm),
    fun m _ => le_sup_of_le_right (le_iSup_of_le ⟨_, m⟩ le_rfl), fun x y => (quot x (by linarith)).trans_le (((𝔤).mono_left le_top).trans (total x (by linarith)).ge),
    fun x y => (total x (by linarith)).trans_le ((near x (by linarith)).trans (add_le_add (quot x (by linarith)).ge (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self)))),
    fun {t x} u v o => ?_, fun {T t} plain x y => ?_⟩
  · have same : (t - x) • (convex P).polar H + (convex P).polar H + x • (convex P).polar H = t • (convex P).polar H + (convex P).polar H := by module
    obtain ⟨ker, slow⟩ := deep.thin .polar wide (v := x • (convex P).polar H) (inside (t := t - x) (by linarith [o.2]) (by linarith [o.1])) (same ▸ inside (by linarith) (by linarith)) o
      (big.smul o.1).1 (Set.mem_of_eq_of_mem (s := {a : Deg H | IsConvex a.1}) (sub_self _) (zero_mem (convex P).Convex))
    replace ker := ker 1 (Y.flat.all.one (big.smul o.1).2) isUnit_one
    rw [same] at ker slow; rw [eq (by linarith) (by linarith)]
    exact (gauge_step φ (smul_le_smul_of_nonneg_right (sub_le_self t o.1.le) big.nonneg) (deep.finite _)).trans (add_le_add (ENNReal.ofReal_le_ofReal (by linarith [le_of_abs_le slow]))
      ((onto (t - x) ⟨by linarith [o.2], by linarith [o.1]⟩).trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self))))
  obtain ⟨⟨a, free⟩, Q, chi, has, span⟩ := And.intro (free_has (Y := Y) plain.1 (plain.2 ▸ big.nonneg) big pos (big.smul (one_pos.trans_le x)).1 (b + B))
    (exists_spanned φ (η := η) bot deep wide lim same)
  have suits := plain.1.suits large plain.2 ∅ Y.flat.Cᵐᵒᵖ
  have fin := (lattice_rows Y H pos).isFinite
  have := main (l := stage X H ∅ Y.flat.Cᵐᵒᵖ) (Γ := Robustness.Inner.shift (lattice_rows Y H pos).toSub (t • (convex P).polar H)) (Z := Robustness.Inner.shift bot.toSub (t • (convex P).polar H))
    suits (plain.1.acts _) (fun _ => fin _) (fun _ => relations_le φ small _) (free.mono le_add_self le_rfl)
    (((suits.thick suits.mem has.thick).twist (X.self.all.rich H).toAmple _).twist (X.self.all.rich H).toAmple _)
    (span.shift fin (t • (convex P).polar H) (Set.forall_mem_image.2 fun j (o : j ≤ B) => by
      have u : 1 ≤ j + t := le_add_of_nonneg_of_le j.cast_nonneg x
      have v : j + t ≤ B + n := by gcongr
      refine Set.mem_of_eq_of_mem (show j • (convex P).polar H + t • (convex P).polar H = (j + t) • (convex P).polar H by module) ⟨inside u v, eq u v, sub_le_iff_le_add'.2 ?_⟩
      exact ENNReal.toReal_le_add (c := η) (by simpa only [gauge_eq_Rk] using! near u v) (Model.Rk_row_ne_top (deep.finite _) _ _) ENNReal.coe_ne_top))
  refine ⟨a, free.mono le_self_add le_rfl, Eq.subst (motive := T.Has _ b _ _) ?_ (this.mono le_rfl (mul_le_mul_left le_self_add _))⟩
  exact congrArg _ (Finset.sum_congr rfl fun g _ => congrArg (T.t g * ·) (((chi_shift ..).trans (chi_shift ..)).trans (chi _)))

set_option maxHeartbeats 800000 in
theorem exists_reaching {K : ℕ} {M : Y.Mod H} {ω 𝒵} {e : ℝ≥0} (pos : 0 < r) (big : X.IsBig H) (deep : IsDeep 𝐡 (676 * (2 * K)) ω 𝒵 M m) (wide : (d + 2 : ℝ) ≤ K)
    (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (o : θ ∈ Set.Ioc 0 1) (thin : deepModuleThinness d K ω m θ ≤ e / 4) (many : cost d K * m * (cost d K * m) / (r * X.vol (θ • H.1)) ≤ e / 2) :
    ∃ (N : Y.flat.Mod H) (φ : Free.module Y pos H ⟶ N.twist 𝐡), IsDeep 𝐡 (2 * K) (Robustness.Covers.slower ω m) 𝒵 N m ∧ (∀ a, dim N a = dim M a) ∧
      (∀ a b : Deg H, 0 ≤ (b - a).1 → Model.reach N a b 1 = Model.reach M a b 1) ∧
      ∀ t ∈ Set.Icc (1 : ℝ) K, 𝔤 ⊤ (φ.app (t • 𝐡)).hom.range ≤ ↑((d + 1) ^ (d * K) * e) := by
  obtain ⟨⟨pθ, one⟩, ⟨L⟩⟩ := And.intro o (deep.nonempty_flat big)
  have d0 := d.cast_nonneg (α := ℝ); have m0 := deep.nonneg
  have am : IsAmple (Y.all.rich H) 𝐡 := .polar
  have next := deep.next am big (by linarith) L
  have short : IsDeep 𝐡 (2 * K) ω 𝒵 M m := deep.mono am (by linarith)
  have mem {s x : ℝ} {a} (e : s • 𝐡 = a) (u : 0 ≤ s) (y : s ≤ x) : In x 𝐡 a := have k : Dom (Y.all.rich H) (x • 𝐡) a := e ▸ dom_polar u y; ⟨k.1, k.2⟩
  have u := mem (x := K) (one_smul ..) zero_le_one (by linarith)
  have v := mem (x := K) (s := 1 + θ) (a := 𝐡 + θ • 𝐡) (by module) (by linarith) (by linarith)
  have l : (d + 1 : ℝ) ≤ K := by linarith
  obtain ⟨ker, slow⟩ := short.thin am l u v o (big.smul pθ).1 (by rw [sub_self]; exact zero_mem (convex P).Convex)
  obtain ⟨φ, le⟩ := Free.exists_large_hom (v := θ • 𝐡) L big (short.steady am l lim (mem (one_smul ..) zero_le_one (by linarith))) (big.smul pθ).1 (big.smul pθ).3 pos ker
  refine ⟨_, φ, next, Robustness.Covers.dim_next L, fun _ _ => Robustness.Covers.reach_next L, fun s o => coker_le_of_exact next.exact φ pθ ?_ _ (one.trans o.1) (by push_cast; gcongr; linarith [o.2]) (by linarith [o.2])⟩
  refine ((ENNReal.le_ofReal_iff_toReal_le (Model.Rk_row_ne_top (next.finite _) _ _) e.2).2 ?_).trans_eq (ENNReal.ofReal_coe_nnreal (p := e))
  have sum : (QuaternionForms.Rk ⊤ (φ.app (θ • 𝐡)).hom.range).toReal + (QuaternionForms.Rk (φ.app (θ • 𝐡)).hom.range ⊥).toReal = dim M (𝐡 + θ • 𝐡) :=
    (QuaternionForms.Rk.real_add_of_le le_top bot_le (next.finite (θ • 𝐡 + 𝐡))).trans ((Robustness.Covers.dim_next L _).trans (congrArg _ (add_comm ..)))
  have := cost_twist_constant_pos d K
  have few := (div_le_div_of_nonneg_right (mul_le_mul (short.dim_le am l u) (short.dim_le am l v) ENNReal.toReal_nonneg (by positivity)) (mul_pos pos (big.smul pθ).3).le).trans many
  rw [mul_div_assoc] at few
  change dim M 𝐡 * (1 - _ / (r * X.vol (θ • H.1))) - _ ≤ _ at le
  change _ ≤ (e : ℝ); linarith only [sum, few, le, thin, le_of_abs_le slow]

end FormsAsCovers.Summit.Diagonal
