import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois.FrobeniusSurjective
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.GalAux
open Tilt
open PadicHodge (Cfl)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R]
  [hR : Coef p R] [Fintype n] [DecidableEq n] {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} {J : Ivl} {C M : ℝ} {Φ : weil K}
  {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
variable {x : n → Per p R}

theorem nonconstPart_twist_nonconstPart (w) : pr (tw ρ w (pr x)) = pr (tw ρ w x) := by rw [nonconstPart_apply (x := x), map_sub, map_sub, tw_cst, pr_cst_eq_zero, sub_zero]

theorem norm_pr_tw_le (C0 : 0 ≤ C) (hC : ∀ w i j, ‖ρ w i j‖ ≤ C) {w : weil K} (M0 : 0 ≤ M) (h : ∀ y ≠ 1, ‖co y x‖ * gw J (w.1 • y.1) ≤ M) :
    ‖ν J (pr (tw ρ w x))‖ ≤ C * M := sum_le ((hasSum_co.mapL (tw ρ w)).map pr continuous_nonconstPart) fun y => by
  rw [Function.comp_apply, tw_mon]
  obtain rfl | ne := eq_or_ne y 1
  · have (a : n → R) : mon a 1 = cst p a := by ext; simp [mon, Algebra.algebraMap_eq_smul_one]
    simpa [this, pr_cst_eq_zero] using mul_nonneg C0 M0
  · exact norm_nonconstPart_le.trans ((mon_le C0 (hC w) _ le_rfl).trans (mul_le_mul_of_nonneg_left (h y ne) C0))

theorem no_pole (C0 : 0 ≤ C) (hC : ∀ w i j, ‖ρ w i j‖ ≤ C) (hΦ : 0 < deg Φ.1) (bd : ∀ k : ℕ, ‖ν (.pure 0) (pr (tw ρ (Φ ^ k) x))‖ ≤ M)
    {y : basis p} (lt : 1 < ‖y.1‖) : co y (pr x) = 0 := by
  by_contra ne
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hΦ.le
  obtain ⟨k, hk⟩ := ((((tendsto_pow_atTop_atTop_of_one_lt lt).comp ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).comp
    (tendsto_id.atTop_mul_const' (show 0 < m by omega)))).const_mul_atTop (norm_pos_iff.2 ne)).eventually_gt_atTop (C * M)).exists
  simp only [Function.comp_apply, id, ← norm_pow_smul hm] at hk
  have := norm_pr_tw_le (J := .pure (deg (Φ ^ k).1)) (w := (Φ ^ k)⁻¹) (x := pr (tw ρ (Φ ^ k) x)) C0 hC ((norm_nonneg _).trans (bd k)) fun y _ => by
    rw [gw_pure_eq_rpow, Real.rpow_intCast, ← norm_weil_smul, Subgroup.coe_inv, smul_inv_smul]
    simpa only [gw_pure_eq_rpow, Real.rpow_zero, Real.rpow_one] using (co_le _ y).trans (bd k)
  replace := (co_le _ y).trans this
  rw [nonconstPart_twist_nonconstPart, ← tw_mul, inv_mul_cancel, tw_one, gw_pure_eq_rpow, Real.rpow_intCast, ← norm_weil_smul] at this
  exact hk.not_ge this

theorem const_of_compact (h : ∀ w, r (weilToGalois w) = ρ w) (hΦ : 0 < deg Φ.1) {S : Set (n → Per p R)} (c : IsCompact S)
    (mem : ∀ k : ℤ, pr (tw ρ (Φ ^ k) x) ∈ S) : x = cst p (co 1 x) := by
  obtain ⟨C, C0, hC⟩ := exists_bound h
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hΦ.le
  obtain ⟨M, hM⟩ := c.exists_bound_of_continuousOn (f := ν (.pure 0)) continuous_ν.continuousOn
  obtain ⟨u, uS, pos, back⟩ : ∃ u : ℕ → n → Per p R, (∀ k, u k ∈ S) ∧ (∀ y ≠ 1, ‖y.1‖ < 1 ∨ ∀ k, co (y : basis p) (u k) = 0) ∧ ∀ k, pr (tw ρ (Φ ^ k) (u k)) = pr x :=
    ⟨fun k => pr (tw ρ (Φ ^ (-k : ℤ)) x), fun _ => mem _, fun y ne => (lt_or_gt_of_ne fun e => ne (basis_inj (by simpa using e))).imp_right fun lt k =>
      no_pole (M := M) C0 hC hΦ (fun j => by rw [← tw_mul, ← zpow_natCast, ← zpow_add]; exact hM _ (mem _)) lt, fun k => by simp [nonconstPart_twist_nonconstPart, ← tw_mul]⟩
  have J : Ivl := .pure 0
  suffices ν J (pr x) = 0 by rw [← sub_eq_zero, ← nonconstPart_apply]; exact funext fun i => Per.res_injective J (by simpa using congrFun this i)
  refine norm_le_zero_iff.1 (le_of_forall_gt fun δ d0 => ?_)
  obtain ⟨ε, e0, lt⟩ := exists_pos_mul_lt d0 C
  obtain ⟨_, -, φ, mono, t⟩ := (c.image (continuous_ν (J := J))).tendsto_subseq fun k => ⟨u k, uS k, rfl⟩
  obtain ⟨j, hj⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq ε e0
  have le {y : Cfl p} (lt : ‖y‖ < 1) (k : ℕ) (a : n → R) : ‖a‖ * gw J ((Φ ^ k).1 • y) ≤ ‖a‖ * gw J y :=
    mul_le_mul_of_nonneg_left (gaussWeight_mono (by rw [norm_pow_smul hm]; exact pow_le_of_le_one (norm_nonneg _) lt.le (NeZero.ne _))) (norm_nonneg _)
  have ev {y : Cfl p} (a : ℝ) : ∀ᶠ k : ℕ in atTop, ‖y‖ < 1 → a * gw J ((Φ ^ k).1 • y) ≤ ε := eventually_imp_distrib_left.2 fun lt => by
    refine ((((continuous_gaussWeight (J := J)).tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)).const_mul a).eventually_le_const (by simpa)
    simp only [norm_pow_smul hm]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).comp ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).comp (tendsto_id.atTop_mul_const' (by omega)))
  obtain ⟨k, hk, ge⟩ := ((mono.tendsto_atTop.eventually ((eventually_cofinite.1 ((tendsto_co (x := u (φ j)) J).eventually_le_const e0)).eventually_all.2
    fun y _ => ev (y := y.1) ‖co y (u (φ j))‖)).and (eventually_ge_atTop j)).exists
  rw [← back (φ k), ← sub_add_cancel (u (φ k)) (u (φ j)), map_add, map_add, map_add]
  refine (le_add (norm_pr_tw_le C0 hC e0.le fun y ne => ?_) (norm_pr_tw_le C0 hC e0.le fun y ne => ?_)).trans_lt lt
  all_goals obtain l | z := pos y ne; swap; simp [z, e0.le]
  · exact (le l _ _).trans ((co_le J y).trans (by rw [map_sub, ← dist_eq_norm]; exact (hj k ge).le))
  · exact (em _).elim (le l _ _).trans fun no => hk y no l

theorem exists_inertia {w : weil K} {k : ℤ} (e : deg w.1 = deg Φ.1 * k) : ∃ i : inertia K, ofI i * Φ ^ k = w :=
  ⟨⟨(w / Φ ^ k).1, mem_inertia.2 ⟨(w / Φ ^ k).2, by simp [div_eq_mul_inv, e, mul_comm]⟩⟩, div_mul_cancel w _⟩

theorem zpow_ind {P : ℤ → Prop} (zero : P 0) (h : ∀ k, P (k + 1) ↔ P k) (k) : P k :=
  Int.induction_on k zero (fun _ => (h _).2) fun _ a => (h _).1 (by simpa)

theorem le_iff {x y : A} (h : ‖x - y‖ ≤ M) : ‖x‖ ≤ M ↔ ‖y‖ ≤ M := ⟨fun k => by simpa using le_sub k h, fun k => by simpa using le_add k h⟩

theorem eventually_dvd {m : ℕ} (m0 : 0 < m) : ∀ᶠ g in 𝓝 1, ∀ w : Weil p, gal w = g → (m : ℤ) ∣ deg w := by
  have Q := Nat.one_lt_pow m0.ne' hp.out.one_lt
  have : NeZero (p ^ m - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m - 1)
  have per : ζ ^ p ^ m = ζ := by rw [← Nat.sub_add_cancel Q.le, pow_succ, hζ.1, one_mul]
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) ζ).mem_nhds (one_mem _)] with g fix w hg
  obtain ⟨a, b, e, k⟩ : ∃ a b : ℕ, deg w = a - b ∧ ∀ x ∈ digits p, gal w x ^ p ^ a = x ^ p ^ b := w.2
  have one (a : ℕ) := Nat.one_le_pow (a % m) p hp.out.pos
  have red (a : ℕ) : ζ ^ p ^ a = ζ ^ (p ^ (a % m) - 1) * ζ := by
    rw [← pow_succ, Nat.sub_add_cancel (one a)]
    simpa using (Function.IsPeriodicPt.iterate_mod_apply (f := (· ^ p)) (x := ζ) (n := m) (by simpa [Function.IsPeriodicPt, Function.IsFixedPt]) a).symm
  have lt (a : ℕ) := Nat.sub_lt_sub_right (one a) (Nat.pow_lt_pow_right hp.out.one_lt (Nat.mod_lt a m0))
  replace k := k ζ ⟨m, m0, per⟩
  rw [hg, show g ζ = ζ from fix, red a, red b] at k
  rw [e]
  exact Nat.ModEq.dvd (Nat.pow_right_injective hp.out.two_le (Nat.sub_one_cancel (one a) (one b)
    (hζ.pow_inj (lt a) (lt b) (mul_right_cancel₀ (hζ.ne_zero this.1) k)))).symm

theorem tendsto_one {z : weil K → A} (c : Continuous z) (one : z 1 = 0) (nil : ∀ a : A, Tendsto (fun e : ℕ => p ^ e • a) atTop (𝓝 0))
    (h : ∀ ε > 0, ∀ᶠ g in 𝓝 1, ∀ v w, weilToGalois v = g → ‖z (v * w) - (z v + z w)‖ ≤ ε) : Tendsto z ((𝓝 1).comap weilToGalois) (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e0 => ?_
  have ci : Continuous (ofI (K := K)) := continuous_subtype_val.subtype_mk _
  have emb : IsClosedEmbedding fun i : inertia K => weilToGalois (ofI i) :=
    (weilToGalois.continuous.comp ci).isClosedEmbedding fun _ _ e => Subtype.ext (gal_injective congr($e.1))
  have : ∀ᶠ i : inertia K in 𝓝 1, ‖z (ofI i)‖ ≤ ε := ((c.comp ci).norm.tendsto 1).eventually_le_const (show ‖z 1‖ < ε by simpa [one])
  rw [emb.nhds_eq_comap, eventually_comap] at this
  obtain ⟨V, le, o, m⟩ := eventually_nhds_iff.1 ((h ε e0).and this)
  obtain ⟨⟨⟨U, oU⟩, _⟩, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  obtain ⟨Ψ, mΨ, pos⟩ : ∃ Ψ : weil K, weilToGalois Ψ ∈ U ∧ 0 < deg Ψ.1 := by
    obtain ⟨Φ, pos, -⟩ := exists_isFrob K
    obtain ⟨N, a, b⟩ := exists_pow Φ (oU.eventually_mem U.one_mem)
    exact ⟨_, a, by simp [pos, b]⟩
  have lin : ∀ k : ℤ, ‖z (Ψ ^ k) - k • z Ψ‖ ≤ ε := zpow_ind (by simp [one, e0.le]) fun k =>
    le_iff (le_of_eq_of_le (congrArg _ (by rw [add_comm k, zpow_one_add]; module)) ((le _ (hU mΨ)).1 Ψ (Ψ ^ k) rfl))
  obtain ⟨e, he⟩ := ((nil (z Ψ)).norm.eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le pos.le
  refine (((oU.eventually_mem U.one_mem).and ((continuous_subtype_val.tendsto (1 : K.fixingSubgroup)).eventually
    (eventually_dvd (m := d * p ^ e) (mul_pos (by omega) (NeZero.pos _))))).comap weilToGalois).mono fun w ⟨mw, dvd⟩ => ?_
  obtain ⟨k, hk⟩ := dvd w.1 rfl
  obtain ⟨i, rfl⟩ := exists_inertia (Φ := Ψ) (w := w) (k := k * (p ^ e : ℕ)) (by rw [hk, hd]; push_cast; ring)
  rw [map_mul, map_zpow] at mw
  have mi := le _ (hU ((U.mul_mem_cancel_right (U.zpow_mem mΨ _)).1 mw))
  refine mem_closedBall_zero_iff.2 ((le_iff (mi.1 _ _ rfl)).2 (le_add (mi.2 i rfl) ((le_iff (lin _)).2 ?_)))
  rw [mul_smul, natCast_zsmul]; exact (IsUltrametricDist.norm_zsmul_le _ _).trans he

theorem exists_extend {X Y : Type} [TopologicalSpace Y] {f : X → Y} (d : DenseRange f) {z : X → A} (h : ∀ y, ∃ a, Tendsto z ((𝓝 y).comap f) (𝓝 a)) :
    ∃ g : Y → A, Continuous g ∧ ∀ x, g (f x) = z x :=
  let _ := TopologicalSpace.induced f inferInstance
  have e : IsDenseInducing f := ⟨⟨rfl⟩, d⟩
  ⟨e.extend z, e.continuous_extend h, e.extend_eq' h⟩

variable {q : K.fixingSubgroup → K.fixingSubgroup → n → R} (hq : Continuous q.uncurry)
include hq

theorem exists_gal {z : weil K → n → R} (c : Continuous z) (e : ∀ v w, z (v * w) = z v + r (weilToGalois v) *ᵥ z w - q (weilToGalois v) (weilToGalois w)) :
    ∃ g : K.fixingSubgroup → n → R, Continuous g ∧ ∀ w, g (weilToGalois w) = z w := by
  have := hR.ultra; have := hR.complete
  have cr := map_continuous r
  obtain ⟨M, hM⟩ : ∃ M, ∀ w, ‖z w‖ ≤ M := by
    obtain ⟨Φ, -, hΦ⟩ := exists_isFrob K
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun g => r g *ᵥ z Φ - q g (weilToGalois Φ))
      ((cr.matrix_mulVec continuous_const).sub (hq.uncurry_right _)).continuousOn
    obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun i => z (ofI i)) (c.comp (continuous_subtype_val.subtype_mk _)).continuousOn
    refine ⟨max M N, fun w => (hΦ w).elim fun k hk => ?_⟩
    obtain ⟨i, rfl⟩ := exists_inertia hk
    exact zpow_ind (P := fun k => ‖z (ofI i * Φ ^ k)‖ ≤ max M N) (by simp [hN i]) (fun k => le_iff (by
      rw [zpow_add_one, ← mul_assoc, e, add_sub_assoc, add_sub_cancel_left]; exact le_max_of_le_left (hM _ trivial))) k
  have one := tendsto_one (z := (z · - z 1)) (c.sub continuous_const) (sub_self _) (fun a => by
    simpa only [zero_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hR.norm_p).smul_const a) fun ε e0 => by
    obtain ⟨δ, d0, lt⟩ := exists_pos_mul_lt e0 M
    have ev : ∀ᶠ g in 𝓝 1, ∀ i j, ‖(r g - 1) i j‖ ≤ δ := eventually_all.2 fun i => eventually_all.2 fun j =>
      (((cr.sub continuous_const).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa)
    have ev' : ∀ᶠ g in 𝓝 1, ∀ k ∈ Set.univ, ‖q g k - q 1 k‖ ≤ ε := isCompact_univ.eventually_forall_of_forall_eventually fun k _ =>
      ((hq.sub (hq.uncurry_left 1).snd').norm.tendsto (1, k)).eventually_le_const (by simpa)
    filter_upwards [ev, ev'] with g a b v w hv
    refine le_of_eq_of_le (congrArg _ ?_) (le_sub (x := (r g - 1) *ᵥ z w) ((mat_le d0.le a (z w)).trans (by nlinarith [hM w])) (b (weilToGalois w) trivial))
    have := e 1 w
    simp only [one_mul, map_one, Matrix.one_mulVec, Matrix.sub_mulVec, e v, hv] at this ⊢
    linear_combination -this
  rw [tendsto_sub_nhds_zero_iff] at one
  refine exists_extend denseRange_weilToGalois fun g => ?_
  have : ((𝓝 g).comap weilToGalois).NeBot := comap_neBot fun _ => denseRange_weilToGalois.mem_nhds
  have t := tendsto_comap (f := weilToGalois) (x := 𝓝 g)
  generalize (𝓝 g).comap weilToGalois = F at *
  refine cauchy_map_iff_exists_tendsto.1 ((IsUniformAddGroup.cauchy_map_iff_tendsto_swapped _ _).2 ⟨this, ?_⟩)
  have a := t.comp (tendsto_fst (g := F))
  have b : Tendsto (fun v : weil K × weil K => weilToGalois (v.1⁻¹ * v.2)) (F ×ˢ F) (𝓝 1) := by simpa using a.inv.mul (t.comp tendsto_snd)
  have cf : Continuous fun x : (K.fixingSubgroup × K.fixingSubgroup) × (n → R) => r x.1.1 *ᵥ x.2 - q x.1.1 x.1.2 :=
    (cr.fst'.fst'.matrix_mulVec continuous_snd).sub hq.fst'
  have := ((cf.tendsto ((g, 1), z 1)).comp ((a.prodMk_nhds b).prodMk_nhds (one.comp (tendsto_comap_iff.2 b)))).sub
    ((cf.tendsto ((g, 1), z 1)).comp ((a.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at this
  refine this.congr fun v => ?_
  have u := e v.1 (v.1⁻¹ * v.2); have w := e v.1 1
  simp only [Function.comp_apply, mul_inv_cancel_left, mul_one, map_one] at u w ⊢
  linear_combination w - u

theorem main_of (h : ∀ w, r (weilToGalois w) = ρ w) {c : weil K → n → Per p R} (hc : Continuous c)
    (e : ∀ v w, c v + tw ρ v (c w) - c (v * w) = cst p (q (weilToGalois v) (weilToGalois w)))
    (hΦ : IsFrob Φ) {a} (ha : c Φ - (tw ρ Φ x - x) = cst p a) : ∃ z : K.fixingSubgroup → n → R, Continuous z ∧
      (∀ v w, z v + r v *ᵥ z w - z (v * w) = q v w) ∧ ∀ w, c w - cob ρ x w = cst p (z (weilToGalois w)) := by
  obtain ⟨pos, dvd⟩ := hΦ
  obtain ⟨b, cb, hb⟩ : ∃ b : weil K → n → Per p R, Continuous b ∧ ∀ w, c w - cob ρ x w = b w := ⟨_, hc.sub (cob_mem ρ x).1, fun _ => rfl⟩
  rw [← cob_apply, hb] at ha
  replace e (v w) : b (v * w) = b v + tw ρ v (b w) - cst p (q (weilToGalois v) (weilToGalois w)) := by simp only [← hb, ← e, cob_apply, map_sub, tw_mul]; abel
  have inv (w) : ∀ k : ℤ, pr (b (w * Φ ^ k)) = pr (b w) := zpow_ind (by simp) fun k => by
    rw [zpow_add_one, ← mul_assoc, e, ha, tw_cst, map_sub, map_add, pr_cst_eq_zero, pr_cst_eq_zero, add_zero, sub_zero]
  have zero (k : ℤ) : pr (b (Φ ^ k)) = 0 := by simpa [← zpow_one_add, ha, pr_cst_eq_zero] using inv Φ (k - 1)
  obtain ⟨z, hz⟩ : ∃ z : weil K → n → R, ∀ w, b w = cst p (z w) := ⟨_, fun w => const_of_compact h pos
    (isCompact_range (f := fun i => pr (b (ofI i))) (continuous_nonconstPart.comp (cb.comp (continuous_subtype_val.subtype_mk _)))) fun k =>
      (dvd (Φ ^ k * w)).elim fun j hj => (exists_inertia hj).imp fun i hi => (inv _ j).symm.trans (by simp [hi, e, zero, pr_cst_eq_zero])⟩
  simp only [hz, tw_cst, ← map_add, ← map_sub, cst_emb.injective.eq_iff, ← h] at e
  obtain ⟨g, cg, hg⟩ := exists_gal hq (cst_emb.continuous_iff.2 (cb.congr hz)) e
  refine ⟨g, cg, denseRange_weilToGalois.induction_on₂ (isClosed_eq ((cg.fst'.add ((map_continuous r).fst'.matrix_mulVec cg.snd')).sub (cg.comp continuous_mul)) hq)
    fun v w => ?_, fun w => by rw [hb, hz, hg]⟩
  rw [← map_mul, hg, hg, hg, e, sub_sub_cancel]

theorem main (h : ∀ w, r (weilToGalois w) = ρ w) {c : weil K → n → Per p R} (hc : Continuous c)
    (e : ∀ v w, c v + tw ρ v (c w) - c (v * w) = cst p (q (weilToGalois v) (weilToGalois w))) : ∃ z : K.fixingSubgroup → n → R, Continuous z ∧
      (∀ v w, z v + r v *ᵥ z w - z (v * w) = q v w) ∧ ∃ x, ∀ w, c w - cob ρ x w = cst p (z (weilToGalois w)) := by
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  obtain ⟨x, a, ha⟩ := exists_solve h hΦ.1 (c Φ)
  exact (main_of hq h hc e hΦ ha).imp fun _ k => ⟨k.1, k.2.1, x, k.2.2⟩

end ArtinSoluble.L.Blk.GalAux
