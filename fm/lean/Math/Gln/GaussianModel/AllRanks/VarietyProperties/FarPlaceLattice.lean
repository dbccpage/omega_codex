import Gln.GaussianModel.AllRanks.ModeratePlaces.Exceptional
import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section
namespace Grand.Chain
open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec
variable {n : ℕ} {c : Chain n} {g : GL (Fin n) 𝔸}

theorem dwells_iff : c.Dwells g ↔
    c.z = 0 ∧ ∃ a b, a < b ∧ c.Atomic b ∧ (∀ v, g.1 *ᵥ rat v ∈ c.fwd.stab a) ∧ ∀ x ∈ c.fwd.stab b, ∃ v, g.1 *ᵥ rat v = x := by
  refine and_congr_right' ⟨fun ⟨_, _, l, h⟩ => ?_, fun ⟨a, b, l, B, lo, hi⟩ => ?_⟩
  · obtain ⟨a, p, l⟩ := exists_between l
    obtain ⟨b, k, q⟩ := exists_between l
    obtain ⟨A, e⟩ := h a ⟨p, l⟩
    obtain ⟨B, f⟩ := h b ⟨p.trans k, q⟩
    rw [c.group_of_mem A] at e
    rw [c.group_of_mem B] at f
    exact ⟨_, _, c.strictMonoOn_radius 1 A B k, c.atomic_radius B, fun v => e.ge ⟨v, rfl⟩, fun _ m => f.le m⟩
  have A := B.mono l.le
  exact ⟨_, _, (c.timed 1).mono A B l, fun t m => ⟨c.isLowerSet_times 1 m.2.le (B.time_mem 1), Subset.antisymm
    (fun x i => hi x ((B.group_time 1).le (c.group_mono 1 m.2.le i))) (range_subset_iff.2 fun v => c.group_mono 1 m.1.le ((A.group_time 1).ge (lo v)))⟩⟩

theorem Dwells.smul (d : c.Dwells g) (h : GL (Fin n) 𝔸) : (h • c).Dwells (h * g) := by
  obtain ⟨z, a, b, l, B, lo, hi⟩ := dwells_iff.1 d
  have k := c.carries_smul h
  simp only [dwells_iff, Units.val_mul, ← mulVec_mulVec, smul_z]
  refine ⟨z, a, b, l, k.atomic.2 B, fun v => k.mem_stab (lo v), fun x m => (hi _ (k.symm.mem_stab m)).imp fun v e => ?_⟩
  rw [e, mulVec_mulVec, h.mul_inv, one_mulVec]

namespace Blocks
variable (g)

theorem exists_filtered_dwells (z : n ≠ 0) {V : ℝ → Submodule ℚ (Fin n → ℚ)} (mono : Monotone V) (bot : ∀ t ≠ 0, ∀ᶠ r in atBot, t ∉ V r) {s} (l : s < 0) (top : V s = ⊤) :
    ∃ c : Chain n, c.Dwells g ∧ (∀ N : Window, ∃ t ∈ c.times N.mod, (c.ball N t).rank = n) ∧
      ∀ φ : Exponent n, c.G φ.val = ∫ r in Iic 0, ∫ x, φ.val x ∂(Block.count g (V r)).μ := by
  have fin : (range V).Finite := .of_injOn (f := fun W : Submodule ℚ (Fin n → ℚ) => Module.finrank ℚ W) (fun W _ => W.finrank_le) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    exact (le_total a b).elim (fun l => Submodule.eq_of_le_of_finrank_eq (mono l) e) fun l => (Submodule.eq_of_le_of_finrank_eq (mono l) e.symm).symm) (finite_Iic _)
  let B := SimpleFunc.piecewise (Iic 0) measurableSet_Iic (.map (Block.count g) ⟨V, fun _ => (ordConnected_singleton.preimage_mono mono).measurableSet, fin⟩) (.const _ .whole)
  have neg {r} (h : r ≤ 0) : B r = .count g (V r) := by simp [B, h]
  have pos {r} (h : 0 < r) : B r = .whole := by simp [B, h]
  have first : ∀ᶠ r in atBot, ∀ W ∈ range V, V r = W → W = ⊥ := fin.eventually_all.2 fun W _ => by
    obtain e | e := eq_or_ne W ⊥
    · simp [e]
    obtain ⟨t, m, z⟩ := W.ne_bot_iff.1 e
    exact (bot t z).mono fun r a e => (a (e ▸ m)).elim
  let T : Steps n := ⟨B, fun a b l => by
    obtain k | k := le_or_gt b 0
    · simp only [neg k, neg (l.trans k)]; exact Submodule.map_mono (f := embed g) (mono l)
    · simp only [pos k]; exact le_top,
    (first.and (eventually_le_atBot 0)).mono fun r h => by rw [neg h.2, h.1 _ ⟨r, rfl⟩ rfl]; simp [Block.count, Subsingleton.elim (default : (⊥ : Submodule ℚ (Fin n → ℚ))) 0],
    (eventually_gt_atTop 0).mono fun r h => congrArg Block.μ (pos h)⟩
  have a : (T.chain z).Atomic s := fun h => not_hasLine_embed g (h.mono ((T.stab_le l).trans ((congrArg Block.H (neg le_rfl)).trans_le LinearMap.map_le_range)))
  obtain ⟨b, sb, b0⟩ := exists_between l
  have le : T.radii.stab b ≤ (embed g).range.toAddSubgroup := (T.stab_le b0).trans ((congrArg Block.H (neg le_rfl)).trans_le LinearMap.map_le_range)
  have dwells : (T.chain z).Dwells g := dwells_iff.2 ⟨T.z_chain z, s, b, sb, fun h => not_hasLine_embed g (h.mono le),
    fun v => T.le_stab ((congrArg Block.H (neg l.le)).ge ⟨v, top.ge trivial, rfl⟩), fun _ m => le m⟩
  refine ⟨_, dwells, fun N => ⟨_, a.time_mem _, rank_of_embed g (T.z_chain z) (a.time_mem _) fun v => ?_⟩, fun φ => ?_⟩
  · rw [a.group_time (M := N.mod)]; exact T.le_stab ((congrArg Block.H (neg l.le)).ge ⟨v, top.ge trivial, rfl⟩)
  rw [T.val_chain, ← integral_indicator measurableSet_Iic]
  congr with r
  obtain k | k := le_or_gt r 0
  exacts [by simp [T, neg k, k], by simp [T, pos k, k, Block.whole]]

theorem exists_flag_dwells (z : n ≠ 0) {w : (Fin n → ℚ) → ℝ} (pos : ∀ t ≠ 0, 0 < w t) (smul : ∀ k : ℚ, k ≠ 0 → ∀ t ≠ 0, w (k • t) = w t)
    (add : ∀ t ≠ 0, ∀ t' ≠ 0, t + t' ≠ 0 → min (w t) (w t') ≤ w (t + t')) : ∃ c : Chain n, c.Dwells g ∧
      (∀ N : Window, ∃ t ∈ c.times N.mod, (c.ball N t).rank = n) ∧ ∀ φ : Exponent n, c.G φ.val = ∑' t, w t * φ.val (g.1 *ᵥ rat t) := by
  let V (r : ℝ) : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {t | t ≠ 0 → -r ≤ w t}
      zero_mem' := by simp
      smul_mem' k t h z := (h (right_ne_zero_of_smul z)).trans (smul k (left_ne_zero_of_smul z) t (right_ne_zero_of_smul z)).ge
      add_mem' {s t} a b := by
        obtain rfl | x := eq_or_ne s 0
        · rwa [zero_add]
        obtain rfl | y := eq_or_ne t 0
        · rwa [add_zero]
        exact fun z => (le_min (a x) (b y)).trans (add s x t y z) }
  have mem {t r} (z : t ≠ 0) : t ∈ V r ↔ -w t ≤ r := (imp_iff_right z).trans neg_le
  obtain ⟨s, l, top⟩ := (eventually_all.2 fun i => eventually_ge_nhds (neg_lt_zero.2 (pos _ ((Pi.basisFun ℚ (Fin n)).ne_zero i)))).exists_lt
  obtain ⟨c, a, b, e⟩ := exists_filtered_dwells g z (V := V) (fun _ _ l _ h z => (neg_le_neg l).trans (h z)) (fun t z => by simpa only [mem z, not_le] using eventually_lt_atBot _) l
    ((Submodule.eq_top_iff_forall_basis_mem _).2 fun i _ => neg_le.1 (top i))
  refine ⟨c, a, b, fun φ => ?_⟩
  let F (t) := (Icc (-w t) 0).indicator fun _ => φ.val (embed g t)
  have int (t) {f : ℝ → ℝ} (z : f 0 = 0) : ∫ r, f (F t r) = w t * f (φ.val (embed g t)) := by
    obtain rfl | x := eq_or_ne t 0
    · simp [F, z]
    rw [← Function.comp_def f, ← indicator_comp_of_zero z]; simp [Function.comp_def, (pos t x).le]
  obtain ⟨C, bd⟩ : ∃ C, ∀ t ≠ 0, w t ≤ C := by
    obtain ⟨_, ⟨r, rfl⟩, min⟩ := wellFounded_lt.has_min (range V) (range_nonempty V)
    refine ⟨-r, fun t z => le_of_not_ge fun l => min (V (-w t - 1)) ⟨_, rfl⟩ (lt_of_le_not_ge (fun _ h z => by linarith [h z]) fun h => ?_)⟩
    linarith [h (x := t) (fun _ => l) z]
  refine ((e φ).trans ?_).trans ((integral_tsum_of_summable_integral_norm (F := F) (fun t => continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc) ?_).symm.trans
    (tsum_congr fun t => int t (f := id) rfl))
  · rw [← integral_indicator measurableSet_Iic]
    congr with r
    by_cases k : r ≤ 0
    swap; · simp [F, k]
    rw [indicator_of_mem (mem_Iic.2 k), Block.integral_count]
    congr with t
    classical
    obtain rfl | x := eq_or_ne t 0
    exacts [by simp [F], by simp [F, indicator_apply, mem x, k]]
  refine .of_nonneg_of_le (fun _ => by positivity) (fun t => ?_) ((g⁻¹ • φ.val).summable_rat.mul_left C)
  obtain rfl | x := eq_or_ne t 0
  · simp [F]
  rw [int t norm_zero]; exact mul_le_mul_of_nonneg_right (bd t x) (norm_nonneg _)

end Grand.Chain.Blocks

namespace Grand.FarPlace
open Filter Topology 𝔸 Scalar Finset Matrix
variable {n : ℕ} {M : ℝ} {I : Type}
variable [NeZero n] {𝒱 : Ultrafilter I} {s : I → Deep n M}

variable (n) in
theorem exists_chain_dwells [HasField n] (p : 0 < M) : ∃ A, ∀ {I : Type} (𝒱 : Ultrafilter I) (s : I → Deep n M), Tendsto (fun i => (s i).X) 𝒱 atTop →
    ∃ c : Chain n, (c.z = 0 ∧ c.InTube ∧ ∃ g, c.Dwells g) ∧ ∀ T : I → Finset (Fin n → ℚ), (∀ φ : Test (Fin n) ℝ, ∀ᶠ i in 𝒱, Covers (s i).X (T i) φ) → ∀ φ : Exponent n,
      Tendsto (fun i => ∑' t, (s i).term (T i) φ t) 𝒱 (𝓝 (c.val φ)) ∧ |c.val φ| ≤ A * φ.gauge (3 * n + 4) := by
  obtain ⟨A, a, dom⟩ := exists_dom n
  obtain ⟨κ, k, near⟩ := Deep.exists_norm_le n p
  refine ⟨M * κ ^ (2 * n + 4) * A, fun 𝒱 s x => ?_⟩
  obtain ⟨g, tg⟩ := exists_basis p x
  have unit {d : ℤ} (z : d ≠ 0) : ∀ᶠ i in 𝒱, ∀ t, (s i).w ((d : ℚ) • t) = (s i).w t := ((tendsto_prime p x).eventually_gt_atTop d.natAbs).mono fun i l =>
    (s i).smul fun h => z (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h l)
  have (t : Fin n → ℚ) (z : t ≠ 0) : ∃ w > 0, Tendsto (fun i => (s i).w t) 𝒱 (𝓝 w) := by
    obtain ⟨d, d0, m⟩ := (divisible_ne_zero.and (eventually_subset_lattice (isCompact_singleton (x := ratToFinite t)))).exists
    obtain ⟨m, e⟩ := Height.exists_int_of_mem d0 (m _ rfl)
    have : ∀ᶠ i in 𝒱, (s i).w t ∈ Set.Icc M⁻¹ (M * ‖m‖ ^ (n + 3)) := (unit (d := d) (by simpa)).mono fun i h => by
      rw [← h, Int.cast_natCast, e]; exact (s i).on m fun h => smul_ne_zero (Nat.cast_ne_zero.2 d0) z (e.trans (by simp [h]; rfl))
    obtain ⟨w, m, l⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒱.map fun i => (s i).w t) this
    exact ⟨w, (inv_pos.2 p).trans_le m.1, l⟩
  choose! w pos tw using this
  obtain ⟨c, dwells, tube, val⟩ := Chain.Blocks.exists_flag_dwells g (NeZero.ne n) pos
    (fun q z t z' => tendsto_nhds_unique_of_eventuallyEq (tw _ (smul_ne_zero z z')) (tw t z') <| by
      filter_upwards [unit (d := q.den) (by simp), unit (d := q.num) (by simpa)] with i a b
      rw [← a, ← b t, smul_smul]; simp)
    fun t a t' b c => le_of_tendsto_of_tendsto' ((tw t a).min (tw t' b)) (tw _ c) fun i => (s i).add t a t' b c
  change ∀ φ, c.val φ = _ at val
  refine ⟨c, ⟨dwells.1, (c.inTube_iff (.sym 1)).2 (tube _), g, dwells⟩, fun T cov φ => ?_⟩
  have z := φ.val.level_ne_zero
  have semi := φ.val.seminorm_nonneg (2 * n + 4)
  obtain ⟨d, Z, -, sum, small, le⟩ := dom _ z
  replace sum := sum.mul_left (M * φ.val.level ^ (n + 3) * κ ^ (2 * n + 4) * φ.val.seminorm (2 * n + 4))
  have bound : ∀ᶠ i in 𝒱, ∀ t, ‖(s i).term (T i) φ t‖ ≤ M * φ.val.level ^ (n + 3) * κ ^ (2 * n + 4) * φ.val.seminorm (2 * n + 4) * d t := by
    filter_upwards [unit (d := φ.val.level) (by simpa)] with i unit t
    refine le (norm_nonneg _) (by positivity) fun e => ?_
    obtain ⟨m, w0, e⟩ : (s i).vec t ∈ T i ∧ (s i).w t ≠ 0 ∧ φ.val (addr (s i).X ((s i).vec t)) ≠ 0 := by simpa [Deep.term] using e
    have t0 : t ≠ 0 := fun h => e (by simp [h, Deep.vec])
    obtain ⟨u, h⟩ := Height.exists_int_of_mem z (finite_addr _ ((s i).vec t) ▸ lives dvd_rfl z _ e)
    obtain ⟨v, h⟩ := (s i).off ((mulVec_smul ..).trans h) (by rwa [← unit] at w0)
    have f : frac φ.val.level v = t := by simp [frac, ← h, z]
    have ⟨lo, hi⟩ := (s i).on v fun h => t0 (by rw [← f]; ext; simp [frac, h])
    rw [← h, ← Int.cast_natCast, unit] at lo hi
    refine ⟨t0, ratToFinite_mem_iff.2 ⟨v, f⟩, ?_⟩
    grw [Deep.term, ite_eq_left m, norm_mul, Real.norm_of_nonneg ((inv_pos.2 p).le.trans lo), hi, ← pow_mul_le φ.val (by positivity) (near (s i) t),
      show ‖v‖ = φ.val.level * ‖t‖ by rw [← f, norm_frac]; field, div_pow]
    exact le_of_eq (by field)
  have lim : Tendsto (fun i => ∑' t, (s i).term (T i) φ t) 𝒱 (𝓝 (c.val φ)) := by
    refine val φ ▸ tendsto_tsum_of_dominated_convergence sum.summable (fun t => ?_) bound
    obtain rfl | t0 := eq_or_ne t 0
    · simp [Deep.term, Deep.vec]
    refine ((tw t t0).mul ((φ.val.continuous.tendsto _).comp (tg t))).congr' ?_
    have r := ((show Continuous fun u : Fin n → 𝔸 => ‖real u‖ by fun_prop).tendsto _).comp (tg t)
    filter_upwards [cov φ, r.eventually_le_const (lt_add_one _), x.eventually_ge_atTop (‖real (g.1 *ᵥ rat t)‖ + 1)] with i cov a b
    refine (ite_eq_left_iff.2 fun m => (mul_eq_zero_of_right _ (by_contra fun e => m (cov _ ?_ e))).symm).symm
    rw [sq, ← div_le_iff₀ (s i).pos]; exact (Height.norm_le_real_addr (s i).pos _).trans (a.trans b)
  refine ⟨lim, (le_of_tendsto lim.norm (bound.mono fun _ => tsum_of_norm_bounded sum)).trans ?_⟩
  grw [small, φ.val.seminorm_mono (show 2 * n + 4 ≤ 3 * n + 4 by lia)]
  exact le_of_eq (by simp only [Exponent.gauge, Test.gauge]; ring)

end Grand.FarPlace

namespace Grand
open GaussianFoundations Maass
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n]
namespace FarPlace

open Filter Topology in
theorem exists_limit_dwells [NeZero n] (H : FarHeight W n) {M : ℝ} (p : 0 < M) (B : ℝ) : ∃ A, ∀ 𝒱 : Ultrafilter (ExceptionalPlaceData H M B), 𝒱.toFilter ≤ comap ExceptionalPlaceData.k (H.𝒰 : Filter ℕ) →
    ∃ c : Chain n, (c.z = 0 ∧ c.InTube ∧ c.IsFixed ∧ ∃ g, c.Dwells g) ∧ Tendsto ExceptionalPlaceData.order 𝒱.toFilter (𝓝 c.val) ∧ ∀ φ : Exponent n, |c.val φ| ≤ A * φ.gauge (3 * n + 4) := by
  refine (exists_chain_dwells n p).imp fun A h 𝒱 l => ?_
  replace l := tendsto_iff_comap.2 l
  have x := H.tendsto_side.comp l
  have x' : Tendsto (fun i : ExceptionalPlaceData H M B => i.s.X) 𝒱.toFilter atTop := x.congr fun i => i.side.symm
  have cov (φ : Test (Fin n) ℝ) : ∀ᶠ i : ExceptionalPlaceData H M B in 𝒱.toFilter, Scalar.Covers i.s.X (H.window i.k) φ := (l.eventually (H.eventually_covers φ)).mono fun i h => i.side ▸ h
  obtain ⟨c, tube, h⟩ := h 𝒱 ExceptionalPlaceData.s x'
  have fixed := isFixed p x' ExceptionalPlaceData.linear (fun i => H.window i.k) fun T le φ => (h T (fun φ => (cov φ).mono fun i h t a b => le i (h t a b)) φ).1
  replace h := h _ cov
  refine ⟨c, ⟨tube.1, tube.2.1, fixed, tube.2.2⟩, tendsto_pi_nhds.2 fun φ => ?_, fun φ => (h φ).2⟩
  obtain ⟨C, le⟩ := exists_sum_le φ.val φ.integral_eq
  refine sub_zero (c.val φ) ▸ (h φ).1.sub (squeeze_zero_norm' ?_ (mul_zero B ▸ (x.const_div_atTop C).const_mul B))
  exact (l.eventually (H.eventually_covers φ)).mono fun i h => norm_mul_le_of_le i.le (le _ (H.dir i.k).one_le _ h)

end FarPlace

open FarPlace Filter Topology in
theorem FarHeight.exists_farChains [NeZero n] (H : FarHeight W n) {C : ℝ} (e : ∀ k, H.excess k = C) (inj : ∀ k, Function.Injective (H.dir k).site) :
    ∃ X : FarChains H, ∀ x, ∃ g, (X.chain x).Dwells g := by
  obtain ⟨M, pos, B, h⟩ := exists_places n C
  obtain ⟨P, h⟩ := skolem.1 <| (H.tendsto_side.eventually h).mono fun k h => (by rw [← e k] at h; exact h (H.dir k) (inj k) : ∃ P : Finset _, _)
  obtain ⟨A, lim⟩ := exists_limit_dwells H pos B
  let K := {G | MapClusterPt G (comap (ExceptionalPlaceData.k : ExceptionalPlaceData H M B → ℕ) H.𝒰) ExceptionalPlaceData.order}
  have (x : K) : ∃ c : Chain n, (c.z = 0 ∧ c.InTube ∧ c.IsFixed ∧ ∃ g, c.Dwells g) ∧ c.val = x.1 ∧ ∀ φ : Exponent n, |c.val φ| ≤ A * φ.gauge (3 * n + 4) :=
    have ⟨𝒱, l, t⟩ := mapClusterPt_iff_ultrafilter.1 x.2
    (lim 𝒱 l).imp fun c h => ⟨h.1, tendsto_nhds_unique h.2.1 t, h.2.2⟩
  choose c tube val le using this
  have : CompactSpace K := isCompact_iff_compactSpace.1 <| (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_setOfPred_clusterPt
    fun x m φ _ => abs_le.1 (show |x φ| ≤ _ from congrFun (val ⟨x, m⟩) φ ▸ le ⟨x, m⟩ φ)
  have c0 := e 0 ▸ H.excess_pos 0
  refine ⟨⟨K, c, fun x => (tube x).2.1, fun x => (tube x).1, fun x => (tube x).2.2.1,
    fun φ => by simp only [val]; exact (continuous_apply φ).comp continuous_subtype_val,
    ⟨_, A, le⟩, 1 + (1 / M / 2 / C)⁻¹, fun φ σ f s t ε cover => ?_⟩, fun x => (tube x).2.2.2⟩
  refine rk_le_of_places H (P := P) (z := fun k 𝔭 => Weil.primes _ (H.side k ^ n) (.inr 𝔭)) (d' := 3 / C) (fun _ _ => Weil.primes_nonneg ..) (by positivity)
    (h.mono fun k h => ?_) ?_
  · have := H.side_pos k
    rw [FarHeight.unit, e]; constructor
    · grw [← h.1]; exact le_of_eq (by field)
    · grw [sum_le_deg (Weil.primes_nonneg _), Weil.deg_primes_le (by positivity)]; exact le_of_eq (by field)
  have : ∀ᶠ i : ExceptionalPlaceData H M B in comap ExceptionalPlaceData.k H.𝒰, ∃ a, ∀ b, 1 < i.order (φ a b) := mem_iff_ultrafilter.2 fun 𝒱 l => by
    obtain ⟨x, -, t, -⟩ := lim 𝒱 l
    obtain ⟨a, h⟩ := cover ⟨_, mapClusterPt_iff_ultrafilter.2 ⟨𝒱, l, t⟩⟩
    rw [val] at h
    exact (eventually_all.2 fun b => (tendsto_pi_nhds.1 t _).eventually_const_lt (h b)).mono fun _ h => ⟨a, h⟩
  filter_upwards [h, eventually_comap.1 this, H.isLinear] with k h deep lin 𝔭 m
  obtain ⟨z, s, c, x, l, eq⟩ := h.2 𝔭 m
  refine (deep ⟨k, s, c, x.side, l, x.isLinear (inj k) (H.e k) (embeddingInAlgebraicClosure₂ n) fun c t => by
    simpa only [H.site_eq, H.lattice_eq, Far.multAt_shrink] using lin.site_multAt c t⟩ rfl).imp fun a h b => ?_
  rw [eq, neg_mul]; exact neg_le_neg (le_mul_of_one_le_right z.le (h b).le)

end Grand
