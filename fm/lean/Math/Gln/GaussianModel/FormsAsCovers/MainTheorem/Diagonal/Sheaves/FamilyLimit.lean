import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.AmbientLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.TwistMean

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Set Seeds PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} {X : Model P d} (𝔅 : (P → ℝ) → Set X.self.Fn)

local notation "𝔽" => X.self.Fn

def IsBased (E : P → ℝ) (e : ℝ) (s : UltraPower X.F tripleUltrafilter) : Prop := ∃ τ β : ℕ × ℕ × ℕ → 𝔽,
  (∀ θ > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, τ q ∈ 𝔅 (θ • E) ∧ β q ∈ 𝔅 ((e + θ) • E)) ∧ IsUnit (mk₃ τ) ∧ wild X s * mk₃ τ = mk₃ β

structure Base.Spans (B : Base X) (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) : Prop where
  secs : ∀ᶠ E : B.cone in B.deep, ∀ e ≥ 0, ∀ s ∈ B.secs (e • E.1), IsBased 𝔅 E e (raise s)
  wide (n) : ∀ e > 0, ∀ᶠ E : B.cone in B.deep, ∀ s ∈ wide n, IsBased 𝔅 E.1 e s
  exact {D} : 𝔅 D ⊆ X.self.secs D
  top : ∃ n : B.cone → ℕ, Tendsto n B.deep atTop

structure IsSlowFamily (H : P → ℝ) (l : Filter I) (E : I → P → ℝ) (h : I → (convex P).Convex) (A : I → Native X) (τ m : ℝ) (Z : ∀ i, ℝ × ℝ → (A i).Sub) : Prop where
  pos : 0 ≤ τ
  mono (i) : Monotone (Z i)
  full (i a) : (A i).Full (Z i a)
  bounded : ∀ᶠ i in l, ∃ Γ : Deg (h i) → _, (A i).Lattice Γ ∧ Z i (τ, τ) ≤ Γ 0 ∧ 𝔤 (Γ ((τ + 1) • (convex P).polar (h i))) ⊥ ≤ .ofReal m
  base : ∀ᶠ i in l, ∀ ⦃a b e c⦄, a ∈ Icc 0 τ → 0 ≤ b → 0 < e → b + e < c → c ≤ τ → ∀ s ∈ 𝔅 (e • E i), 𝔤 ((Z i (a, b)).map ((A i).y s)) (Z i (a, c)) = 0
  takes {a t θ} : 0 ≤ a → 0 ≤ t → 0 < θ → a + (t + θ, θ) ≤ (τ, τ) → ∀ ε > 0, ∃ η > 0, ∀ c, X.self.IsNearly η (t • H) (X.self.embed c) →
    ∀ᶠ i in l, ∃ w : 𝔽, ‖w‖ ≤ ε ∧ 𝔤 ((Z i a).map ((A i).y (X.self.embed c))) (Z i (a + (t + θ, θ)) ⊔ ((A i).y w).range) ≤ .ofReal ε

variable {𝔅} [NeZero d] {τ m : ℝ}

theorem IsBased.moves_of {A : Native X} (L : A.Limit) {E e s} {Z : ℝ × ℝ → L.host.Sub} (h : IsBased 𝔅 E e s) (pos : 0 ≤ e) (mono : Monotone Z) (fin : 𝔤 (Z (τ, τ)) ⊥ ≠ ∞)
    (base : ∀ ⦃a b e c⦄, a ∈ Icc 0 τ → 0 ≤ b → 0 < e → b + e < c → c ≤ τ → ∀ s : _ → 𝔽, (∀ᶠ q in tripleUltrafilter, s q ∈ 𝔅 (e • E)) → 𝔤 ((Z (a, b)).map (L.w (mk₃ s))) (Z (a, c)) = 0) :
    L.host.Moves τ Z e s := fun a b c x z lt top => by
  obtain ⟨σ, β, mem, unit, eq⟩ := h
  obtain ⟨θ, p, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  let W := L.host.low Z (a, b + θ)
  have above (y) (m : y ∈ Ico 0 (b + θ)) : Z (a, y) ≤ W := (le_iSup (fun y : Ico 0 (b + θ) => Z (a, y)) ⟨y, m⟩).trans (Gauge.le_closure ..)
  have below : W ≤ (𝔤).closure (Z (a, b + θ)) := Gauge.closure_mono _ (iSup_le fun y => mono ⟨le_rfl, y.2.2.le⟩)
  have onto := gauge_ker (f := L.w (mk₃ σ)) (N := W) (Gauge.closed_closure _ _ (by
    rw [Gauge.map_left]; refine (Gauge.closure_left ..).trans ((Gauge.iSup_eq_zero _).2 ?_)
    rintro ⟨y, u, v⟩
    obtain ⟨δ, q, l⟩ := exists_pos_mul_lt (sub_pos.2 v) 3
    dsimp only at l ⊢
    rw [← Gauge.map_left]
    exact le_zero_iff.1 ((Gauge.anti_right _ (above (y + 2 * δ) ⟨by linarith, by linarith⟩)).trans (base x u q (by linarith) (by linarith) _ ((mem δ q).mono fun _ => And.left)).le)))
    (ne_top_of_le_ne_top fin (by grw [below, Gauge.closure_left, mono (b := (τ, τ)) ⟨x.2, show b + θ ≤ τ by linarith⟩]))
  rw [LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map L.w)).1, inf_bot_eq, Gauge.self] at onto
  grw [← le_zero_iff, above b ⟨z, by linarith⟩, Gauge.triangle _ _ ((W.map (L.w (mk₃ σ))).map (L.host.y s)) _, Gauge.map_le, ← onto, zero_add, ← Submodule.map_comp,
    show L.host.y s ∘ₗ _ = _ from (map_mul L.w ..).symm.trans (congrArg _ eq), Gauge.map_left, below, Gauge.closure_left, ← Gauge.map_left,
    base x (b := b + θ) (by linarith) (e := e + θ) (by linarith) (by linarith) top _ ((mem θ p).mono fun _ => And.right)]

theorem IsBased.moves {A : Native X} (L : A.Limit) {E e s} {Z : ℝ × ℝ → A.Sub} (h : IsBased 𝔅 E e s) (pos : 0 ≤ e) (mono : Monotone Z) (fin : 𝔤 (Z (τ, τ)) ⊥ ≠ ∞)
    (base : ∀ ⦃a b e c⦄, a ∈ Icc 0 τ → 0 ≤ b → 0 < e → b + e < c → c ≤ τ → ∀ s ∈ 𝔅 (e • E), 𝔤 ((Z (a, b)).map (A.y s)) (Z (a, c)) = 0) : L.host.Moves τ (L.lim <| Z ·) e s :=
  h.moves_of L pos (fun _ _ l => L.mono (mono l)) (ne_top_of_le_ne_top fin (L.gauge_bot _)) fun _ _ _ _ x y z u v _ m => L.null (m.mono fun _ => base x y z u v _)

theorem gauge_le_add_inf {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) (U U' K : Submodule R V) : G U U' ≤ G U (U' ⊔ K) + G ((U ⊔ U') ⊓ K) ⊥ := by
  refine (G.triangle U (U ⊓ (U' ⊔ K)) U').trans (add_le_add (G.self_inf ..).le ((G.mono_left ?_).trans ((G.self_sup _ U').trans_le (G.anti_right bot_le))))
  rw [inf_comm _ K, ← sup_inf_assoc_of_le _ le_sup_right, inf_comm U]; gcongr; exact le_sup_left

theorem Native.Limit.gauge_slow {A : Native X} (L : A.Limit) {h : (convex P).Convex} (big : X.IsBig h) {Γ : Deg h → _} (k : A.Lattice Γ) {Z Z'} (sub : Z ⊔ Z' ≤ Γ 0) {s σ : 𝔽}
    (u : IsUnit σ) (a : σ ∈ secs X (τ • h.1)) (b : σ * s ∈ secs X (τ • h.1)) (c w) : 𝔤 ((L.lim Z).map (L.host.y (raise s))) (L.lim Z') ≤
      𝔤 (Z.map (A.y (X.self.embed c))) (Z' ⊔ (A.y w).range) + .ofReal (‖w‖ + ‖s - X.self.embed c‖) * 𝔤 (Γ ((τ + 1) • (convex P).polar h)) ⊥ := by
  have lim := L.isLimit k
  have wide := (IsAction.keeps _).1 (lim.keeps_wide big)
  obtain ⟨r, x, y, small⟩ := exists_dvd_both (Model.diag₃ w) (termwise X (s - X.self.embed c))
  rw [norm_hom, OpHom.rank_map] at small
  rw [L.y_raise]
  refine (gauge_le_add_inf _ _ _ (L.w r).range).trans (add_le_add ?_ ?_)
  · grw [← L.gauge, ← L.map, L.sup, ← Submodule.map_top (A.y w), ← L.map, LinearMap.map_le_range (p := L.lim ⊤), show (L.w (mk₃ fun _ => w)).range ≤ _ from range_le_of_dvd _ x,
      ← Gauge.sup_self _ ((L.lim Z).map (L.w (mk₃ _)))]
    refine Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, Submodule.mem_sup_right (range_le_of_dvd _ y ⟨v, rfl⟩), ?_⟩)
    rw [show (mk₃ fun _ => X.self.embed c) = termwise X (X.self.embed c) from (wild_mk fun _ => c).symm.trans ((congrArg _ (raise_mk fun _ => c).symm).trans (wild_raise _)),
      ← LinearMap.add_apply, ← map_add, ← map_add, add_sub_cancel]
  have into := (L.mono sub).trans (lim.le_plus big 0)
  rw [L.sup, sup_le_iff] at into
  have top := gauge_share X.self.flat.C 𝔤 L.w ((UltraPower.mk_surjective late).forall.2 fun c =>
    wide _ (Model.Over.fn_const (Y := X.self.flat) c ▸ Model.Over.fn_mem_wideSec (Model.Over.const_mem_sub (Y := X.self.flat) c _)))
    (lim.finite_plus (τ • (convex P).polar h)) (termwise X σ * r)
  rw [← Gauge.map_eq _ ((Module.End.isUnit_iff _).1 ((u.map (termwise X)).map L.w)).1, Submodule.map_bot]
  refine (Gauge.mono_left _ ((Submodule.map_inf_le _).trans (inf_le_inf ?_ (by rw [map_mul]; exact (LinearMap.range_comp ..).ge)))).trans (top.trans (mul_le_mul' ?_ ?_))
  · rw [Submodule.map_sup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
    exact sup_le (Submodule.map_le_iff_le_comap.2 (into.1.trans (wide _ (by rw [sub_zero]; exact b))))
      (Submodule.map_le_iff_le_comap.2 (into.2.trans (wide _ (by rw [sub_zero]; exact a))))
  · grw [← ofReal_norm, rank_mul_le_right, small]
  · grw [plus_le _ _ one_pos, Gauge.closure_left, L.gauge_bot, add_smul]

omit [NeZero d] in
theorem IsLarge.isBig {H h : P → ℝ} (large : IsLarge H) (cv : IsConvex h) (le : H ≤ h) : X.IsBig h := by
  obtain ⟨κ, p, above⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X.isConvex_first)).exists
  have small := X.isBig_first.smul (inv_pos.2 p)
  exact ⟨cv, large.nonneg.trans le, small.3.trans_le (Free.vol_mono X small.1 cv (((inv_smul_le_iff_of_pos p).2 above).trans le))⟩

variable {B : Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {H : P → ℝ} {l : Filter I} {E : I → B.cone} {h : I → (convex P).Convex} {A : I → Native X}

theorem IsSlowFamily.loose {Z} (k : IsSlowFamily 𝔅 H l (E ·) h A τ m Z) (spans : B.Spans 𝔅 wide) (large : IsLarge H) (eq : ∀ i, (h i).1 = H + E i) (deep : Tendsto E l B.deep)
    (L : ∀ i, (A i).Limit) : Deep.Loose wide ⟨E, h, eq, deep, (L · |>.host)⟩ τ m fun i a => (L i).lim (Z i a) := by
  have above : ∀ᶠ i in l, H ≤ (h i).1 := (deep.eventually (B.eventually_le 0 one_pos)).mono fun i z => eq i ▸ le_add_of_nonneg_right (by simpa using z)
  have bound : ∀ᶠ i in l, 𝔤 (Z i (τ, τ)) ⊥ ≤ .ofReal m := (k.bounded.and above).mono fun i ⟨⟨Γ, lattice, sub, size⟩, z⟩ => (Gauge.mono_left _ (sub.trans (by
    simpa [Module.End.one_eq_id] using lattice.maps (a := 0) (b := (τ + 1) • (convex P).polar (h i)) 1
      (X.self.all.one (by simpa using! smul_nonneg (add_nonneg k.pos zero_le_one) (large.nonneg.trans z)))))).trans size
  refine ⟨fun i _ _ le => (L i).mono (k.mono i le), fun i a => (L i).full (k.full i a), bound.mono fun i => ((L i).gauge_bot _).trans, ?_, fun n e p => ?_, fun {a t θ} x y z top ε p => ?_⟩
  · filter_upwards [bound, k.base, deep.eventually spans.secs] with i b base mem e p s o using (mem e p s o).moves _ p (k.mono i) (ne_top_of_le_ne_top (by simp) b) base
  · filter_upwards [bound, k.base, deep.eventually (spans.wide n e p)] with i b base mem s o using (mem s o).moves _ p.le (k.mono i) (ne_top_of_le_ne_top (by simp) b) base
  obtain ⟨δ, q, small⟩ := (((ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 0))).add (ENNReal.Tendsto.mul_const (b := .ofReal m)
    (ENNReal.tendsto_ofReal (tendsto_id.add tendsto_id)) (by simp))).eventually_le_const (u := ε) (by simpa)).exists_gt
  obtain ⟨⟨η, pη, takes⟩, κ, big⟩ := And.intro (k.takes x y z top δ q) (large.eventually_le X.isConvex_first).exists
  filter_upwards [Ioc_mem_nhdsGT q, Ioc_mem_nhdsGT pη, nhdsWithin_le_nhds (((continuous_mul_const κ).tendsto' 0 0 (zero_mul _)).eventually_le_const z)]
    with ν ⟨pν, u⟩ ⟨_, v⟩ (narrow : ν * κ ≤ θ) s ⟨⟨c, near, sec⟩, σ, den, unit, num⟩
  filter_upwards [takes c (sec.mono v le_rfl), k.bounded, above] with i ⟨w, rank, close⟩ ⟨Γ, lattice, sub, size⟩ le
  have room : t + θ ≤ τ := (le_add_of_nonneg_left x.1).trans top.1
  have nonneg := large.nonneg
  have deg : t • H + ν • X.first ≤ τ • (h i).1 := by
    grw [big, smul_smul, ← add_smul, narrow, room]; exact smul_le_smul_of_nonneg_left le (by linarith)
  refine ((L i).gauge_slow (large.isBig (h i).2 le) lattice ((sup_le (k.mono i (top.trans' (le_add_of_nonneg_right ⟨add_nonneg y z.le, z.le⟩))) (k.mono i top)).trans sub)
    unit (sections_mono₂ ((le_add_of_nonneg_left (smul_nonneg y nonneg)).trans deg) den) (sections_mono₂ deg num) c w).trans ?_
  grw [close, rank, near, u, size]; exact small

end FormsAsCovers.Summit.Diagonal
