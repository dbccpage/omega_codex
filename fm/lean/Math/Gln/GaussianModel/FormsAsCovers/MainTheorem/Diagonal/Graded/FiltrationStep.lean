import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.Basis
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Seeds Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal Pointwise

variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} [OpField K] {D : P → ℝ} {A : Set Site} {ε t : ℝ}

local notation "𝔽" => X.self.Fn

theorem gauge_map_le {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (ρ : K →+* Module.End R N) {Z Z' : Submodule R N} (top : ∀ c, Z ≤ Z.comap (ρ c))
    (bot : ∀ c, Z' ≤ Z'.comap (ρ c)) (fin : G Z Z' ≠ ∞) (c : K) : G (Z.map (ρ c)) Z' ≤ ‖c‖ₑ * G Z Z' := by
  let σ : K →+* Module.End R (N ⧸ Z') := .mk' ⟨⟨fun c => Z'.mapQ Z' _ (bot c), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp
  let : Module K (N ⧸ Z') := .compHom _ σ
  have : SMulCommClass K R (N ⧸ Z') := ⟨fun c => (σ c).map_smul⟩
  let : Consts K K := ⟨.id K⟩
  have e (Z : Submodule R N) : G (Z.map Z'.mkQ) ⊥ = G Z Z' := by rw [G.map_bot, Z'.ker_mkQ]
  have m (c : K) : emb K K c • Z.map Z'.mkQ = (Z.map (ρ c)).map Z'.mkQ := (Submodule.map_comp ..).symm.trans (Submodule.map_comp (ρ c) Z'.mkQ Z)
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => .ofReal (‖c‖ + ε) * G Z Z') (ENNReal.Tendsto.mul_const (m := fun ε => .ofReal (‖c‖ + ε))
    (tendsto_nhdsWithin_of_tendsto_nhds ((ENNReal.continuous_ofReal.comp (continuous_const_add ‖c‖)).tendsto' 0 _ (by simp))) (.inr fin)) (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  obtain ⟨_, -, h⟩ := exists_smul_le K (N ⧸ Z') G c p
  simpa only [m, e] using h (Z.map Z'.mkQ) fun c _ => (m c).trans_le (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (top c)))

theorem exists_annihilator {b : 𝔽} (m : b ∈ allDegreeSections X) (pos : 0 < ε) : ∃ ρ ∈ allDegreeSections X, b * ρ = 0 ∧ 1 - ‖b‖ - ε ≤ ‖ρ‖ := by
  obtain ⟨⟨D, c, m⟩, z, rfl⟩ := And.intro m (mk₂_surjective b)
  have big := X.isBig_first
  have sum := Divisors.add_mem c big.1
  obtain ⟨θ, near, p : 0 < θ⟩ := (((X.tendsto_vol sum big.1).eventually_le_const (lt_mul_of_one_lt_right big.3 (lt_add_of_pos_right 1 pos))).and eventually_mem_nhdsWithin).exists
  have wide := big.smul (inv_pos.2 p)
  have vol : X.vol (D + X.first + θ⁻¹ • X.first) ≤ X.vol (θ⁻¹ • X.first) * (1 + ε) := by
    have q := (inv_pos.2 p).le
    rw [← inv_smul_smul₀ (ne_of_gt p) (D + _), ← smul_add, X.vol_smul (Divisors.add_mem (Divisors.smul_mem (le_of_lt p) sum) big.1) q, X.vol_smul big.1 q, mul_assoc]; gcongr
  generalize θ⁻¹ • X.first = U at wide vol
  have cv := Divisors.add_mem big.1 wide.1
  let Q (q : ℕ × ℕ) (ρ : X.F) (δ : ℝ) := X.self.IsNearly δ (X.first + U) (X.self.embed ρ) ∧ ‖z q * ρ‖ ≤ δ ∧ 1 - ‖z q‖ - ε ≤ ‖ρ‖ + δ
  have this (q) : Nonempty {a : X.F × ℝ // a.2 < 1 → Q q a.1 a.2} := ⟨(0, 1), by simp⟩
  obtain ⟨ρ, lim⟩ := Free.exists_tendsto (l := iteratedPairUltrafilter) (ℓ := 𝓝 0) (fun q (a : {a : X.F × ℝ // a.2 < 1 → Q q a.1 a.2}) => a.1.2) fun V v => by
    obtain ⟨δ, p, mem⟩ := Eventually.exists_gt v
    filter_upwards [((mk_mem_secs' c).1 m).eventually (Model.Over.eventually_fraction c big.1 big.3 (ε := δ / 3) (by positivity))] with q ⟨τ, a, β, b, large, close⟩
    obtain ⟨ρ, k, _, -, rank, e⟩ := Free.exists_fraction (g := 0) (ε := ‖X.self.fn β‖ + ε) c wide.1 wide.3 (by positivity) ((Rk.anti_right bot_le).trans
      ((Free.Rk_map_le sum wide.1 b).trans (by grw [vol, mul_assoc]; have := wide.3; gcongr; nlinarith [Laurent.rank_le_one (X.self.fn β)])))
    obtain ⟨w, eq⟩ := mk₂_surjective (X.self.fn (τ * ρ))
    have small : ‖mk₂ (z q * w ·)‖ < δ := by
      rw [show mk₂ (z q * w ·) = X.self.embed (z q) * mk₂ w from map_mul mk₂ (fun _ => z q) w, eq, ← sub_zero (_ * _), ← map_zero X.self.fn, ← e.trans (zero_mul _), map_mul, map_mul,
        ← mul_assoc, ← sub_mul]
      grw [rank_mul_le_left, close]; linarith
    obtain ⟨i, x, y, h⟩ := ((((mk_mem_secs' cv).1 (mem_secs_of_mem_self_secs cv ⟨_, X.self.all.mul a k, eq.symm⟩)).eventually ((Model.Over.hasBasis_nearby _).mem_of_mem p)).and
      (((tendsto_mk₂ _).eventually_le_const small).and ((tendsto_mk₂ w).eventually_const_le (sub_lt_self _ (by positivity : 0 < δ / 3))))).exists
    refine ⟨⟨(w i, δ), fun _ => ⟨x, y, ?_⟩⟩, mem⟩
    have := (norm_le_norm_add_norm_sub _ _).trans (add_le_add ((rank_mul_le_left ..).trans (X.self.embed.rank_map _).le) close)
    have f := rank_frobenius (X.self.fn τ) 1 (X.self.fn ρ)
    simp only [mul_one, one_mul, norm_one, eq, map_mul] at f h ⊢; linarith
  have good := (lim.eventually_lt_const one_pos).mono fun q => (ρ q).2
  refine ⟨mk₂ (ρ · |>.1.1), ⟨_, cv, (mk_mem_secs' cv).2 ((Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun δ p =>
    (good.and (lim.eventually_le_const p)).mono fun _ h => h.1.1.mono h.2 le_rfl)⟩, ?_, ?_⟩
  · rw [← map_mul]; exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto (tendsto_mk₂ _) lim (good.mono fun _ h => h.2.1))
  · simpa only [add_zero] using le_of_tendsto_of_tendsto (((tendsto_mk₂ z).const_sub 1).sub_const ε) ((tendsto_mk₂ _).add lim) (good.mono fun _ h => h.2.2)

abbrev residue (l : List (𝔽 × 𝔽)) : 𝔽 := (l.map fun p => p.1 * p.2).sum

theorem exists_exact {l : List (𝔽 × 𝔽)} (h : ∀ p ∈ l, IsTight p.1 ∧ p.2 ∈ allDegreeSections X) (pos : 0 < ε) :
    ∃ ρ ∈ allDegreeSections X, ‖residue l * ρ‖ ≤ ε ∧ 1 - ‖ρ‖ ≤ ε + ‖residue l‖ := by
  have tight : IsTight (residue l) := List.sum_induction IsTight (fun a b x y ε p T c =>
    (IsTight.common (toFinite {a, b}) (by simp [x, y]) (half_pos p) c).imp fun σ ⟨m, o, k⟩ => let ⟨u, i, x⟩ := k a (by simp); let ⟨v, j, y⟩ := k b (by simp)
      ⟨m, o, _, add_mem i j, by grw [mul_add, add_sub_add_comm, norm_add_le, x, y, add_halves]⟩) (.of_mem (zero_mem _))
    (List.forall_mem_map.2 fun p m => (h p m).1.mul (.of_mem (h p m).2))
  obtain ⟨σ, -, -, b, m, near⟩ := tight _ (half_pos pos) ∅ countable_empty
  obtain ⟨ρ, m, e, k⟩ := exists_annihilator m (half_pos pos)
  have := (norm_le_norm_add_norm_sub _ _).trans (add_le_add (rank_mul_le_right ..) near)
  refine ⟨ρ, m, ?_, by linarith⟩
  grw [← rank_unit_mul σ.isUnit, ← sub_zero (_ * _), ← e, ← mul_assoc, ← sub_mul, rank_mul_le_left, near]; linarith

namespace Pairing
variable {S : Pairing X} {C : S.Contacts} {W W' : Submodule S.Φᵐᵒᵖ S.U} {N : Set S.E} {f : S.E} {s : X.self.Fn}

variable (S A W) in
structure Off : Prop where
  keeps {f : S.E} : f ∈ S.ring → Lies A f → W ≤ W.comap (S.act f)

namespace Off

theorem of_lies (h : ∀ f ∈ N, Lies Aᶜ f) : S.Off A (S.ideal N) := ⟨fun m l => Submodule.map_le_iff_le_comap.1 (map_ideal m fun g i => commute_of_lies l (h g i))⟩

theorem sup (x : S.Off A W) (y : S.Off A W') : S.Off A (W ⊔ W') :=
  ⟨fun m l => sup_le ((x.keeps m l).trans (Submodule.comap_mono le_sup_left)) ((y.keeps m l).trans (Submodule.comap_mono le_sup_right))⟩

theorem closure (h : S.Off A W) : S.Off A (Rk.closure W) := ⟨fun m l => (Rk.closure_mono (h.keeps m l)).trans (Rk.closure_comap ..).le⟩

end Off

variable (S A W W') in
structure IsStep : Prop where
  le : W' ≤ W
  finite : Rk W W' ≠ ∞
  top : S.Off A W
  bot : S.Off A W'
  onto ⦃s : 𝔽⦄ : s ∈ allDegreeSections X → IsUnit s → Lies A s → Rk W (W.map (S.act (S.x s)) ⊔ W') = 0

theorem x_mem : s ∈ allDegreeSections X → S.x s ∈ S.ring | ⟨_, c, m⟩ => x_ring c m

theorem Rk_coker (fin : Rk W W' ≠ ∞) (top : W ≤ W.comap (S.act f)) (bot : W' ≤ W'.comap (S.act f)) : Rk W (W.map (S.act f) ⊔ W') = Rk (W ⊓ W'.comap (S.act f)) W' := by
  have e := Rk.map_add_comap _ bot W
  rw [← ENNReal.add_right_inj (ENNReal.add_ne_top.1 (e ▸ fin)).1, e, ← Rk.sup_left, sup_of_le_right (Submodule.map_le_iff_le_comap.2 top)]

theorem Contacts.Point.off (J : C.Point t) (sub : A ⊆ range even) : S.Off A (S.ideal J.N) :=
  .of_lies fun f m => (J.lies f m).mono (disjoint_halves.mono sub J.subset).subset_compl_left

theorem Contacts.Point.isStep (J : C.Point t) (free : S.IsFree) (sub : A ⊆ range even) (top : S.Off A W) (bot : S.Off A W') (a : S.ideal J.N ≤ W') (b : W' ≤ W)
    (c : W ≤ S.all ⊔ S.ideal J.N) : S.IsStep A W W' := by
  have fin := ne_top_of_le_ne_top (J.finite free) ((Rk.mono_left c).trans (Rk.sup_self ..).le)
  refine ⟨b, ne_top_of_le_ne_top fin (Rk.anti_right a), top, bot, fun s m u l => nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_)⟩
  have keeps := (J.off sub).keeps (x_mem m) (S.x.lies_iff.2 l)
  grw [← a, Rk_coker fin (top.keeps (x_mem m) (S.x.lies_iff.2 l)) keeps, c, sup_comm, sup_inf_assoc_of_le _ keeps, Rk.self_sup]
  obtain ⟨⟨δ, z, h⟩, D, cv, m⟩ := And.intro (J.exists_ker_le free pos) m
  refine le_trans ?_ ((h ⟨u.unit, 1, ∅, finite_empty, _, Divisors.sup_mem cv convex_zero, sections_mono₂ le_sup_left m, one_mem_secs_of_nonneg le_sup_right, by simp⟩
    ⟨⟨l.mono (disjoint_halves.mono sub J.subset).subset_compl_right, .of_fixed smul_one⟩, nofun⟩ (C.mono z.le le_rfl C.empty)).trans (by simp))
  simp only [Rule.val_den, Units.val_one, map_one, mul_one, u.unit_spec]; gcongr; exact le_sup_right

theorem IsStep.closure (h : S.IsStep A W W') : S.IsStep A (Rk.closure W) (Rk.closure W') := ⟨Rk.closure_mono h.le, by simpa using h.finite, h.top.closure, h.bot.closure,
  fun _ m u l => by grw [Rk.closure_left, ← le_zero_iff, ← Rk.le_closure W, ← Rk.le_closure W', h.onto m u l]⟩

namespace IsStep
variable (h : S.IsStep A W W') (free : S.IsFree) {j : X.self.Fn →+* X.self.Fn} (on : ∀ s, Lies A (j s))
include h

theorem comap_le (m : s ∈ allDegreeSections X) (u : IsUnit s) (l : Lies A s) (U) : Rk (W ⊓ .comap (S.act (S.x s)) U) W' ≤ Rk U W' := by
  have ker := (Rk_coker h.finite (h.top.keeps (x_mem m) (S.x.lies_iff.2 l)) (h.bot.keeps (x_mem m) (S.x.lies_iff.2 l))).symm.trans (h.onto m u l)
  grw [Rk.triangle _ (W ⊓ W'.comap (S.act (S.x s))), ker, Rk.inf_inf, Rk.comap_le]; simp

include free on

theorem share (s) : Rk (W.map (S.act (S.y (j s)))) W' ≤ ‖s‖ₑ * Rk W W' :=
  gauge_map_le Rk ((Module.toModuleEnd S.Φᵐᵒᵖ S.U).comp (S.y.toRingHom.comp j)) (fun s => h.top.keeps (free.y_ring _) (S.y.lies_iff.2 (on s)))
    (fun s => h.bot.keeps (free.y_ring _) (S.y.lies_iff.2 (on s))) h.finite s

theorem map_le (agree : ∀ c, S.x (j (emb X.self.C 𝔽 c)) = S.y (j (emb _ _ c))) (mem : ∀ s ∈ allDegreeSections X, j s ∈ allDegreeSections X) (m : s ∈ allDegreeSections X) (f : S.E) :
    Rk (W.map (S.act f)) (W.map (S.act (f * S.x (j s))) ⊔ W'.map (S.act f)) ≤ .ofReal (1 - ‖s‖) * Rk W W' := by
  obtain ⟨c, l, u⟩ := exists_isUnit_add X.self.C s
  grw [map_mul_act, ← Submodule.map_sup, Rk.map_le, Rk.triangle, h.onto (mem _ (add_mem m ⟨0, convex_zero, emb_const_mem_secs c le_rfl⟩)) (u.map j) (on _), zero_add, ← l,
    ← (emb _ 𝔽).rank_map c, ofReal_norm, ← h.share free on, ← agree]
  refine le_trans (Rk.mono_left (sup_le ?_ (by order))) ((Rk.sup_self _ (W.map (S.act (S.x (j s))) ⊔ W')).trans_le (Rk.anti_right le_sup_right))
  rintro _ ⟨v, x, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨v, x, rfl⟩, _, Submodule.mem_sup_left ⟨v, x, rfl⟩, by
    rw [map_add j, map_add S.x, add_comm]; exact (add_smul ..).symm⟩

end IsStep

end Pairing

end FormsAsCovers.Summit.Diagonal
