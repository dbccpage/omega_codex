import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Relations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeLimit

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {a b e v : Deg H} {r : ℝ}

def Thicker (N : Y'.Mod H) (M : Y.Mod H) : Prop := (∀ a b : Deg H, 0 ≤ (b - a).1 → reach N a b 1 = reach M a b 1) ∧
  ∀ ⦃a v w : Deg H⦄ ⦃r⦄, Cvx v → IsAmple (X.self.all.rich H) (w - v) → Kernels M a w r → Kernels N a v r

theorem Thicker.refl {M : Y.Mod H} (fin : ∀ a, elen (M.obj a) ≠ ∞) : Thicker M M := ⟨fun _ _ _ => rfl, fun a _ _ _ _ am k => k.anti (fin a) am.nef⟩

theorem Thicker.next {N : Y'.Mod H} {M : Y.Mod H} (h : Thicker N M) (L : Flat fun _ => N) (big : X.IsBig H) (plain : IsPlain N) : Thicker (Over.spread L.mod) M :=
  .intro (fun a b z => (reach_next L z).trans (h.1 a b z)) fun _ v w _ c ⟨x, p, l⟩ k => kernels_next L big plain (half_pos p) c (h.2 (c.add (Cvx.polar.smul (half_pos p).le)) ⟨_, half_pos p, 
    Cvx.nef (a := w - v - x • Tests.Space.polar H) l (by change _ = _ - (x / 2) • Tests.Space.polar H; module)⟩ k)

theorem reach_of_loss {E : Y.Cx H} {M N : Y.Mod H} {p K} (f : Transport.Frame.rowsOf E ⟶ N) (g : M ⟶ N) (nef : p ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) ((K : ℝ) • p) a)
    (null : ∀ a, Rk (f.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (f.app a).hom.range = 0) (inj : Function.Injective (g.app a)) (fin : elen (M.obj a) ≠ ∞) :
    ∀ s, Model.dim M a ≤ reach M a (a + v) s + cost d K * Transport.loss p v (Y.all.of v s) E := fun s => by
  have c₁ := Transport.cost_twist_constant_pos d K
  have small : Rk (mul (Transport.Frame.rowsOf E) a (a + v) s).hom.ker ⊥ ≤ .ofReal (cost d K * Transport.loss p v (Y.all.of v s) E) := by
    grw [← Transport.cost_lossAt_le_const_mul_loss nef dom, ← Transport.isoError_le_lossAt 0, ← Summit.Robustness.Hodge.shiftDefect_rowModule_eq_isoError,
      Over.mul, add_sub_cancel_left]
    exact le_add_right (α := ℝ≥0∞) (Transport.Frame.gauge_eq ..).ge
  have key : Rk (mul M a (a + v) s).hom.ker ⊥ ≤ Rk (mul (Transport.Frame.rowsOf E) a (a + v) s).hom.ker ⊥ := calc
    _ = Rk ((mul M a (a + v) s).hom.ker.map (g.app a).hom) ⊥ := by rw [← Rk.map_eq inj, Submodule.map_bot]
    _ ≤ Rk (mul N a (a + v) s).hom.ker ⊥ := Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun x (k : _ = _) => (map_mul_apply g x).symm.trans ((congrArg _ k).trans (map_zero _)))
    _ ≤ Rk (((mul N a (a + v) s).hom.ker.comap (f.app a).hom).map (f.app a).hom) ⊥ := by
      grw [Submodule.map_comap_eq, Rk.triangle _ ((f.app a).hom.range ⊓ (mul N a (a + v) s).hom.ker), Gauge.inf_right, Rk.eq_zero inf_le_left, Rk.mono_left le_top, (null a).2]; simp
    _ ≤ Rk ((f.app (a + v)).hom.ker.comap (mul (Transport.Frame.rowsOf E) a (a + v) s).hom) ⊥ :=
      (Rk.map_bot ..).trans_le (Rk.mono (fun x k => (map_mul_apply f x).trans k) bot_le)
    _ ≤ _ := by grw [Rk.triangle _ (.comap (mul (Transport.Frame.rowsOf E) a (a + v) s).hom ⊥), Rk.comap_le, (null _).1, zero_add]; rfl
  have : Summit.Products.Rough.Finite' Y.C (M.obj a) := ⟨fin⟩
  have sum := Summit.Products.Rough.dim_map_eq_sub_dim_inf_ker (mul M a (a + v) s).hom ⊤
  rw [Submodule.map_top, top_inf_eq] at sum
  exact (sub_eq_iff_eq_add.1 sum.symm).trans_le (add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (mul_nonneg c₁.le (Transport.loss_nonneg ..)) (key.trans small)))

variable {g : Degrees X H} {c : Numbers} {δ : ℝ} {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)}

theorem Level.exact_coker {n K ω j s} (S : Level g c δ 𝒵 R Y' n K ω) (win : InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p a) (cv : Cvx v) (eq : a + v = b) (k : Kernels (S.N j) (a + g.h) v r)
    (m : s ∈ Y'.all.sec v) : Rk (S.Γ b) (S.Ker j b ⊔ (S.Γ a).map (S.ρ (Y'.fn s))) ≤ .ofReal (Model.dim (M j) (b + g.h) - Model.dim (M j) (a + g.h) * ‖Y'.fn s‖ + r) + .ofReal c.η := by
  subst eq
  obtain ⟨T, -, -, val, -, φ, top, ker, onto⟩ := (S.side j).shows
  have am := ample_of g.ample (div_pos c.mem.1 four_pos) win.low Y'
  have : ∀ a, Summit.Products.Rough.Finite' Y'.C ((S.N j).obj a) := fun a => ⟨(S.deep j).finite a⟩
  rw [top am, top (am.add cv), ker (am.add cv), Rk.closure_left, ← Submodule.map_top]
  calc _ ≤ Rk ⊤ ((mul T a (a + v) s).hom.range ⊔ (φ.app (a + v)).hom.ker) := by
        refine (Rk.anti_right ?_).trans (Rk.map_le ..)
        rw [Submodule.map_sup, sup_comm]
        refine sup_le_sup (Rk.le_closure _) ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, Rk.le_closure _ ⟨x, rfl⟩, (val.comm (mem_step m a) x).symm⟩
    _ ≤ Rk ⊤ ((φ.app a).hom.range.map (mul ((S.N j).twist g.h) a (a + v) s).hom) := by
        rw [← Submodule.comap_map_eq, ← Rk.map_left]
        refine Rk.mono le_top ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, ⟨x, rfl⟩, map_mul_apply φ x⟩
    _ ≤ _ := (Rk.top_map_le ..).trans (add_le_add ((ENNReal.ofReal_toReal (Rk.ne_top (M := (S.N j).obj _) _ _)).ge.trans (ENNReal.ofReal_le_ofReal
      ((Summit.Products.Rough.ex_of_le (V := (S.N j).obj _) le_top).trans_le (by
        have key := k.le ((S.deep j).plain.isOver _) cv m
        rw [add_right_comm a] at key
        rw [mul_twist, ← S.dim, ← S.dim, sub_add]; exact sub_le_sub_left (sub_le_iff_le_add.2 key) _)))) (onto win))

theorem Level.coker_le {n K ω j ψ} (S : Level g c δ 𝒵 R Y' n K ω) (W : LimitAmbientSpace S.ρ) (keeps : Thicker (S.N j) (M j)) (win : InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p (a - e))
    (am : IsAmple (X.self.all.rich H) e) (cv : Cvx (b - a)) (wider : IsAmple (X.self.all.rich H) (v - (b - a + e))) (k : Kernels (M j) (a - e + g.h) v r)
    (m : ψ ∈ Y'.wideSec ↑(b - a)) : Rk (W.sub (S.Γ b)) (W.sub (S.Ker j b) ⊔ (W.sub (S.Γ a)).map (W.act ψ)) ≤
      .ofReal (Model.dim (M j) (b + g.h) - Model.dim (M j) (a - e + g.h) * ‖ψ‖ + r) + .ofReal c.η := by
  obtain ⟨z, rfl, lim⟩ := (mem_wideSec cv).1 m
  obtain ⟨x, near⟩ := Diagonal.Seeds.exists_diagonal_choice_eventually (p := fun k q (x : Y'.all.sec e × Y'.all.sec ↑(b - a + e)) => 1 - ‖Y'.fn x.1‖ ≤ 1 / (k + 1) ∧ ‖z q * Y'.fn x.1 - Y'.fn x.2‖ ≤ 1 / (k + 1)) fun j =>
    (lim.eventually (eventually_fraction cv am.nef (vol_pos g.big am) (Nat.one_div_pos_of_nat (n := j)))).mono fun q ⟨τ, i, β, j, u, l⟩ =>
      ⟨(⟨τ, i⟩, ⟨β, j⟩), fun _ le => ⟨(sub_le_comm.1 u).trans (Nat.one_div_le_one_div le), l.trans (Nat.one_div_le_one_div le)⟩⟩
  have unit : IsUnit (mk₃ fun q => Y'.fn (x q).1) := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
    le_of_tendsto ((tendsto_mk₃ _).const_sub 1) ((near k).mono fun _ => And.left))))
  have eq : mk₃ z * mk₃ (fun q => Y'.fn (x q).1) = mk₃ fun q => Y'.fn (x q).2 := by
    rw [← sub_eq_zero, ← map_mul, ← map_sub, ← norm_le_zero_iff]
    exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k => le_of_tendsto (tendsto_mk₃ _) ((near k).mono fun _ => And.right)
  have low := ample_of g.ample (div_pos c.mem.1 four_pos) win.low Y'
  have sub : (W.sub (S.Γ (a - e))).map (W.act (mk₃ fun q => Y'.fn (x q).2)) ≤ (W.sub (S.Γ a)).map (W.act (mk₃ z)) := by
    rw [← eq, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    refine Submodule.map_mono (Submodule.map_le_iff_le_comap.2 ((W.eq _).le fun q => ?_))
    rw [(S.side j).shows.top low, (S.side j).shows.top (sub_add_cancel a e ▸ low.add am.nef), ← Submodule.map_le_iff_le_comap, Rk.le_closure_iff, Rk.map_left, Rk.closure_left]
    refine Rk.eq_zero ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ((S.side j).shows.e.comm (s := Y'.toEven (x q).1) (by rw [sub_sub_cancel]; exact toEven_mem (x q).1.2) y).trans (by rw [fn_toEven])⟩
  have norm := tendsto_mk₃ fun q => Y'.fn (x q).2
  rw [← eq, show ‖mk₃ z * mk₃ fun q => Y'.fn (x q).1‖ = ‖mk₃ z‖ from unit.exists_right_inv.elim fun w k => (rank_mul_le_left ..).antisymm
    (by simpa only [mul_assoc, k, mul_one] using rank_mul_le_left (mk₃ z * mk₃ fun q => Y'.fn (x q).1) w)] at norm
  refine ENNReal.le_of_forall_pos_le_add fun ε p fin => (Rk.triangle ..).trans ((add_le_add ((W.p.Rk_sup (A := fun _ => S.Ker j b) _).trans (W.p.los
    (((ENNReal.tendsto_ofReal (((norm.const_mul _).const_sub _).add_const r)).add_const _).eventually_le_const (ENNReal.lt_add_right fin.ne (ENNReal.coe_pos.2 p).ne') |>.mono fun q =>
      le_trans (by simpa only [fn_toEven, norm_hom] using S.exact_coker win (cv.add am.nef) (b := b) (by module) (keeps.2 (cv.add am.nef) wider k) (toEven_mem (x q).2.2) :
        Rk (S.Γ b) (S.Ker j b ⊔ (S.Γ (a - e)).map (S.ρ (ev (Y'.fn (x q).2)))) ≤ _)))) ((Rk.sup_sup ..).trans ?_)).trans (add_zero _).le)
  rw [Rk.self, (W.eq _).map, Rk.closure_left, Rk.eq_zero sub, zero_add]

def Presented.IsThin (S : Presented g c δ 𝒵 R Y') : Prop := ∀ j ⦃a b e v : Deg H⦄ ⦃r ψ⦄, InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p (a - e) → IsAmple (X.self.all.rich H) e → Cvx (b - a) →
  IsAmple (X.self.all.rich H) (v - (b - a + e)) → Kernels (M j) (a - e + g.h) v r → ψ ∈ Y'.wideSec ↑(b - a) →
    Rk (S.Γ b) (S.Ker j b ⊔ (S.Γ a).map (S.ρ ψ)) ≤ .ofReal (Model.dim (M j) (b + g.h) - Model.dim (M j) (a - e + g.h) * ‖ψ‖ + r) + .ofReal c.η

theorem Level.exists_presented_isThin {Y' : X.Over} {ω} (S : Level g c δ 𝒵 R Y' 1 (676 * (26 * c.range d)) ω) (e : slower ω c.s = c.ω) (keeps : ∀ j, Thicker (S.N j) (M j)) :
    ∃ S : Presented g c δ 𝒵 R Y', S.IsThin ∧ ∀ j, Thicker (S.N j) (M j) := by
  obtain ⟨W⟩ := nonempty_backports S.ρ
  have L := fun j => ((S.deep j).nonempty_flat g.big).some
  have := c.K0
  refine ⟨⟨⟨W.U, W.act, _, _, _, _, S.free.isImage_limitAmbientSpace g.big W, fun j => e ▸ (S.deep j).next (g.ap _) g.big (by positivity) (L j), fun j a => (dim_next ..).trans (S.dim j a), S.bounded,
    fun j => (S.side j).toLimitAmbientSpace W (L j), S.links.links_limitAmbientSpace W⟩, fun {a b f} x h => W.keeps fun ε z => ?_, W.closed,
    fun x y m => ⟨(S.free.sub_le_comap_act g.big W).2 x y m, fun j => ((S.side j).image.sub_le_comap_act g.big W).2 x y m⟩⟩, fun j _ _ _ _ _ _ => S.coker_le W (keeps j),
    fun j => (keeps j).next (L j) g.big (S.deep j).plain⟩
  obtain ⟨θ, k, mθ, tiny, lt⟩ := ((h _ (half_pos z)).and (inter_mem (Ioc_mem_nhdsGT c.mem.1) (inter_mem
    (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c.m / X.vol g.u * X.vol a * (1 + d / c.T))).eventually_le_const (u := ε / 2) (by simpa)) (Ioc_mem_nhdsGT z)))).exists
  exact k.mono fun q k => (S.links.moves x mθ (half_pos z).le k).imp fun _ h =>
    ⟨h.1.trans lt.2, h.2.trans (ENNReal.ofReal_le_ofReal ((add_le_add tiny le_rfl).trans (add_halves ε).le))⟩

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_thinly {K : ℝ} (K0 : 0 ≤ K) : ∀ᶠ K' in atTop, ∀ {ω T η} (s), Tendsto ω (𝓝[>] 0) (𝓝 0) → T ∈ Set.Ioc 0 1 → 0 < η →
    ∃ c : Numbers, c.K = K ∧ c.T = T ∧ c.η = η ∧ c.s = s ∧ ∀ {Y : X.Over} {H} (g : Degrees X H) {δ 𝒵} {M : Bool → Y.Mod H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)), 0 < δ →
      (∀ j, IsDeep g.p K' ω 𝒵 (M j) s) → ∃ S : Presented g c δ 𝒵 R Y.flat.flat, S.IsThin ∧ ∀ j, Thicker (S.N j) (M j) := by
  obtain ⟨K₁, first, z₁⟩ := ((exists_first X (K + 2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨K₂, second, far⟩ := ((exists_side X K0).and (eventually_ge_atTop (676 * (676 * (26 * ((d + 2) * (K + 8))))))).exists
  filter_upwards [eventually_ge_atTop (26 * K₁), eventually_ge_atTop (676 * K₂)] with K' l₁ l₂ ω T η s lim mem η0
  obtain ⟨η₁, small, second⟩ := second (tendsto_slower lim s) mem η0 s
  obtain ⟨m, m0, first⟩ := first (ω := (2 * ω ·)) (by simpa using lim.const_mul 2) (div_pos mem.1 four_pos) small.1 (2 * s)
  obtain ⟨m', m'0, second⟩ := second m m0
  let c : Numbers := ⟨K, T, η, m, m', s, _, K0, mem, η0, m0, m'0, tendsto_slower (tendsto_slower (tendsto_slower lim s) s) s⟩
  refine ⟨c, rfl, rfl, rfl, rfl, fun {Y H} g δ 𝒵 M R δ0 deep => ?_⟩
  have fin := fun j => (deep j).finite
  have rest {Y₁ : X.Over} {V : Type} [AddCommGroup V] [Module Y₁.Cᵐᵒᵖ V] {ρ : Y₁.Fn →+* Module.End Y₁.Cᵐᵒᵖ V} {Γ : Part H ρ} (free : Γ.IsFree (m / X.vol g.u)) {N : Bool → Y₁.Mod H}
      (deep : ∀ j, IsDeep g.p K₂ (slower ω s) 𝒵 (N j) s) (eq : ∀ j a, dim (N j) a = dim (M j) a) (keeps : ∀ j, Thicker (N j) (M j))
      (φ : ∀ j, Γ.mod ⟶ (N j).twist g.h) {Rel}
      (links : Links g c R 2 ρ Γ.row Rel fun j a => Rk.closure ((Part.ker (φ j)).row a))
      (onto : ∀ j a, InConvexDegreeRange (T / 4) g.u (K + 2) g.p a → Rk ⊤ ((φ j).app a).hom.range ≤ .ofReal η₁) : ∃ S : Presented g c δ 𝒵 R Y₁.flat, S.IsThin ∧ ∀ j, Thicker (S.N j) (M j) :=
    have L := fun j => ((deep j).nonempty_flat g.big).some
    let ⟨W⟩ := nonempty_backports ρ
    Level.exists_presented_isThin (ω := slower (slower ω s) s) ⟨W.U, W.act, _, _, _, _, free.image.isImage_limitAmbientSpace g.big W,
      fun j => ((deep j).mono (g.ap _) far).next (g.ap _) g.big (by positivity) (L j), fun j a => (dim_next ..).trans (eq j a), fin,
      fun j => (second g (φ j) W (L j) δ0 (deep j) free (onto j)).some, links.links_limitAmbientSpace W⟩ rfl fun j => (keeps j).next (L j) g.big (deep j).plain
  have pos := div_pos m0 (vol_pos g.big g.ample)
  have sum := IsDeep.total (fun j => (deep j).mono (g.ap Y) l₁) (g.ap Y) z₁
  obtain ⟨L⟩ := sum.nonempty_flat g.big
  obtain ⟨φ, onto⟩ := first L pos g.big (g.au Y) g.le sum g.near (div_mul_cancel₀ _ (vol_pos g.big g.ample).ne')
  have L₁ := fun j => ((deep j).nonempty_flat g.big).some
  choose π tracks using fun j => exists_next_map g.big sum.thick L (L₁ j) (proj M j) g.h
  exact rest (isFree_free pos) (fun j => ((deep j).mono (g.ap Y) l₂).next (g.ap Y) g.big (far.trans_lt' (by positivity)) (L₁ j)) (fun _ => dim_next _)
    (fun j => (Thicker.refl (fin j)).next (L₁ j) g.big (deep j).plain) (φ ≫ π ·)
    (links_first (c := c) (isFree_free pos) sum.thick φ π tracks fun a w => (onto a w).trans (ENNReal.ofReal_le_ofReal small.2))
    fun j a w => (congrArg (Rk ⊤) (LinearMap.range_comp (φ.app a).hom ((π j).app a).hom)).trans_le
      ((Rk.top_map_le ..).trans ((add_le_add ((tracks j a).coker (r := 0) (isWhole_next ..).onto (isWhole_next ..).onto
        (.of_forall fun _ => (Rk.eq_zero fun v _ => Function.surjective_eval (β := fun j => (M j).obj _) j v).le)) (onto a w)).trans (zero_add _).le))

end FormsAsCovers.Summit.Robustness.Covers
