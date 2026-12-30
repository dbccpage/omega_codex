import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SheetUnits

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter Topology Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {c : AnnulusChart X}
theorem u1_lim (M : CompletedChartRing c) (R : c.Y → ℂ_[p] → Prop) (tot : ∀ W, ∃ y, R W y) (h : ∀ η > 0, ∃ a, ∀ W y, R W y → ‖M.e W a - y‖ ≤ η) : ∃ a, ∀ W y, R W y → M.e W a = y := by
  choose a ha using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := a) (fun n : ℕ => 1 / (n + 1 : ℝ)) (fun n m N k k' => by
    rw [dist_eq_norm]
    refine (M.nm _ _).2 fun W => ?_
    obtain ⟨y, r⟩ := tot W
    rw [map_sub, ← sub_sub_sub_cancel_right _ _ y, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((ha n W y r).trans (by gcongr)) ?_)
    rw [norm_neg]; exact (ha m W y r).trans (by gcongr)) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨l, fun W y r => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' ((((continuous_e₂ M W).tendsto _).comp hl).sub_const y).norm tendsto_one_div_add_atTop_nhds_zero_nat fun n => ha n W y r))⟩
theorem u1_cl (M : CompletedChartRing c) {I : Type} [Finite I] (R : c.Y → I → Prop) (h : ∀ i j, i ≠ j → ∃ a, ∀ W, (R W i → M.e W a = 1) ∧ (R W j → M.e W a = 0)) (f : I → ℂ_[p]) : ∃ a, ∀ W i, R W i → M.e W a = f i := by
  classical
  have := Fintype.ofFinite I
  choose! a ha using h
  refine ⟨∑ i, M.k (f i) * ∏ j ∈ Finset.univ.erase i, a i j, fun W i r => ?_⟩
  simp only [map_sum, map_mul, map_prod, M.ek]
  rw [Finset.sum_eq_single i (fun j _ n => by rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ i⟩) ((ha j i n W).2 r), mul_zero]) (by simp),
    Finset.prod_eq_one fun j m => (ha i j (Finset.mem_erase.1 m).1.symm W).1 r, mul_one]
theorem u1_gl (ht : Transcendental (Qb p) t) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) {f : X.Ω} (h : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s f ∈ V) :
    ∃ q : (Qb p)[X], q.eval (X.ev V t) = 1 ∧ ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ W → aeval t q * f ∈ W := by
  classical
  obtain ⟨-, n, a, -, a1, e, a2⟩ := exists_equation_isSizePredicate_coeff ht f
  choose P Q q1 q2 q3 using fun i => exists_monic_coprime_aeval_div ht (a1 i)
  have k : (∏ i ∈ Finset.range n, Q i).eval (X.ev V t) ≠ 0 := by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i o => denom_eval_ne_zero_of_mem_place ht v m (q1 i).ne_zero (q2 i) (q3 i ▸ a2 _ 1 (isSizePredicate_mem_place V) h i (Finset.mem_range.1 o))
  refine ⟨C (eval (X.ev V t) (∏ i ∈ Finset.range n, Q i))⁻¹ * ∏ i ∈ Finset.range n, Q i, by rw [eval_mul, eval_C, inv_mul_cancel₀ k], fun W w o => ?_⟩
  rw [map_mul, mul_assoc]
  refine mul_mem (aeval_mem_and_ev_aeval w o _).1 ((W.valuation_le_one_iff _).1 (valuation_root_le_of_coeff_le W.valuation (n := n) (a := fun i => a i * aeval t (∏ i ∈ Finset.range n, Q i) ^ (n - i)) ?_ fun i l => ?_))
  · generalize aeval t (∏ i ∈ Finset.range n, Q i) = y
    rw [← mul_zero (y ^ n), ← e, mul_add, mul_pow, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i o => ?_)
    rw [← pow_sub_mul_pow y (Finset.mem_range.1 o).le]; ring
  · rw [one_pow, W.valuation_le_one_iff, show n - i = n - i - 1 + 1 by omega, pow_succ', ← mul_assoc]
    refine mul_mem ?_ (pow_mem (aeval_mem_and_ev_aeval w o _).1 _)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 l), map_mul, ← mul_assoc, q3, div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental ht (q1 i).ne_zero)]
    exact mul_mem (aeval_mem_and_ev_aeval w o _).1 (aeval_mem_and_ev_aeval w o _).1
theorem u1_sep (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {K : Subgroup X.Au} (le : K ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ K)) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) (un : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ K) :
    ∃ b, (∀ s ∈ K, s b = b) ∧ (∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ W → ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s b ∈ W) ∧ X.ev V b = 1 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s ∉ K → X.ev V (s b) = 0 := by
  obtain ⟨S, fS, hS⟩ := g
  obtain ⟨T, fT, hJ, -⟩ := exists_finite_eq_Fx_union ev_holds₂ hp ht (Set.mem_insert t X.ConstantField₃) fS (U := K)
    (fun s hs => hS s (Fx_le_Fx_of_subset (Set.union_subset Set.subset_union_right fun _ o => .inl (.inr o)) hs)) le
  obtain ⟨b, b1, b2, b3⟩ := exists_element_separating_conjugates ev_holds₂ hp ht v fT hJ un
  obtain ⟨q, q1, q2⟩ := u1_gl ht v m fun s hs => (b3 s hs).1
  have f : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (aeval t q) = aeval t q := fun s hs => apply_eq_self_of_mem_adjoin hs (IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ t))
  have e : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), X.ev V (s (aeval t q * b)) = X.ev V (s b) := fun s hs => by rw [map_mul, f s hs, place_ev_mul v (aeval_mem_and_ev_aeval v m q).1 (b3 s hs).1, (aeval_mem_and_ev_aeval v m q).2, q1, one_mul]
  refine ⟨aeval t q * b, fun s hs => by rw [map_mul, f s (le hs), b1 s hs], fun W w o s hs => ?_, (e 1 (one_mem _)).trans b2, fun s hs n => (e s hs).trans ((b3 s hs).2 n)⟩
  have := smul_mem_PP_of_mem_Fx_insert_Cs (Z := Set.univ) (inv_mem hs) ⟨w, o, trivial⟩
  simpa using mem_smul_valuationSubring_iff_inv_apply_mem.1 (q2 _ this.1 this.2.1)
section
variable {w : AbsoluteValue X.Ω ℝ} {D : Derivation (Qb p) X.Ω X.Ω} {L : IntermediateField (Qb p) X.Ω} {W : ResidueDisc₂ X.Ω} {s : X.Ω} (vc : ∀ a, w (X.c a) = ‖a‖) (dk : IsDiscParameter₂ w D L W s) {U : X.ValuationRings} (u : PlaceLiesInLocalDisc p W U)
include u
theorem u1_sz {a} (m : a ∈ W.A) : a ∈ U ∧ (W.valuation a < 1 → ‖X.ev U a‖ < 1) := by
  obtain ⟨b, h, k⟩ := u.2 a m
  exact ⟨mem_of_valuation_sub_c_lt_one (Pl_Qb_iff_Pl_padic.1 u.1) h, (ev_eq_of_valuation_sub_c_lt_one (Pl_Qb_iff_Pl_padic.1 u.1) h).symm ▸ k⟩
include vc dk
omit u in
theorem u1_sc {f} (m : f ∈ L) (r : ∀ U, PlaceLiesInLocalDisc p W U → f ∈ U) {μ : Qb p} (n : μ ≠ 0) (l : w f ≤ ‖μ‖) : X.c μ⁻¹ * f ∈ W.A := (dk.2.2.1 _).2 ⟨mul_mem (L.algebraMap_mem _) m, by
  rw [map_mul, vc, norm_inv]; exact (inv_mul_le_one₀ (norm_pos_iff.2 n)).2 l, fun U u => mul_mem (c_mem_valuationSubring (Pl_Qb_iff_Pl_padic.1 u.1) _) (r U u)⟩
theorem u1_le {f} (m : f ∈ L) (r : ∀ U, PlaceLiesInLocalDisc p W U → f ∈ U) : ‖X.ev U f‖ ≤ w f := not_lt.1 fun l => by
  have n := norm_pos_iff.1 ((w.nonneg f).trans_lt l)
  have := (u1_sz u (u1_sc vc dk m r n l.le)).2 (CurveTowers.G.a0_lt dk.1 (by rw [map_mul, vc, norm_inv]; exact (inv_mul_lt_one₀ (norm_pos_iff.2 n)).2 l))
  rw [place_ev_c_mul (Pl_Qb_iff_Pl_padic.1 u.1) _ (r U u), inv_mul_cancel₀ n, norm_one] at this
  exact this.false
theorem u1_l1 {a} (m : a ∈ W.A) : ‖X.ev U a‖ ≤ 1 := (u1_le vc dk u ((dk.2.2.1 a).1 m).1 ((dk.2.2.1 a).1 m).2.2).trans ((dk.2.2.1 a).1 m).2.1
omit vc u in
theorem u1_tr (d : D s ≠ 0) : Transcendental (Qb p) s := fun h => by
  obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 h
  exact d (D.map_algebraMap a)
omit vc in
theorem exists_eq_eval_add_sub_eval_mul (d : D s ≠ 0) {a} (m : a ∈ W.A) : ∃ a' ∈ W.A, a = X.c (X.ev U a) + (s - X.c (X.ev U s)) * a' := by
  obtain ⟨ms, _, -, -, -, h⟩ := dk.2.2.2.2.2
  obtain ⟨b, -, b1, b2⟩ := (h U _ u (valuation_sub_placeValue_lt_one (Pl_Qb_iff_Pl_padic.1 u.1) (u1_sz u ms).1)).2 ⟨a, m⟩
  refine ⟨_, b2, ?_⟩
  have n : s - X.c (X.ev U s) ≠ 0 := fun e => u1_tr dk d (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 e).symm⟩)
  rw [ev_eq_of_valuation_sub_c_lt_one (Pl_Qb_iff_Pl_padic.1 u.1) b1]
  exact (add_sub_cancel _ _).symm.trans (congrArg _ (mul_div_cancel₀ _ n).symm)
omit vc in
theorem u1_ex (d : D s ≠ 0) {a} (m : a ∈ W.A) (n : ℕ) : ∃ P : (Qb p)[X], ∃ a' ∈ W.A, a = aeval s P + (s - X.c (X.ev U s)) ^ n * a' := by
  induction n with
  | zero => exact ⟨0, a, m, by simp⟩
  | succ n ih =>
    obtain ⟨P, b, o, rfl⟩ := ih
    obtain ⟨a', o', e⟩ := exists_eq_eval_add_sub_eval_mul dk u d o
    refine ⟨P + (Polynomial.X - C (X.ev U s)) ^ n * C (X.ev U b), a', o', ?_⟩
    simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, ← c_eq_algebraMap₂]
    linear_combination (s - X.c (X.ev U s)) ^ n * e
theorem u1_dn {L₀ W₀} (d : D s ≠ 0) (d₀ : IsDiscParameter₂ w D L₀ W₀ s) (l : W₀.A ≤ W.A) : PlaceLiesInLocalDisc p W₀ U := ⟨u.1, fun a m => ⟨_, valuation_sub_placeValue_lt_one (Pl_Qb_iff_Pl_padic.1 u.1) (u1_sz u (l m)).1, fun o => by
  have v := Pl_Qb_iff_Pl_padic.1 u.1
  obtain ⟨ms, -, -, -, h, -⟩ := d₀.2.2.2.2.2
  obtain ⟨V, z, e⟩ := h 0 (by simp)
  obtain ⟨a', o', k⟩ := exists_eq_eval_add_sub_eval_mul d₀ z d m
  rw [ev_eq_of_valuation_sub_c_lt_one (Pl_Qb_iff_Pl_padic.1 z.1) e, map_zero, sub_zero] at k
  have s1 := u1_sz u (l ms)
  have s2 := (u1_sz u (l o')).1
  rw [k, place_ev_add v (c_mem_valuationSubring v _) (mul_mem s1.1 s2), placeValue_const v, place_ev_mul v s1.1 s2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((u1_sz z m).2 o) ?_)
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (s1.2 dk.2.1.2.1) (u1_l1 vc dk u (l o'))⟩⟩
omit vc u in
theorem u1_pt (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (d : D s ≠ 0) : ∃ V, PlaceLiesInLocalDisc p W V ∧ ∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g s ∈ V := by
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly ht s
  have tr := u1_tr dk d
  have : ∀ᶠ z in cofinite, ∀ y ∈ C, ∀ V ∈ X.PP s {z}, V.valuation y = 1 := (Finset.eventually_all _).2 fun y m => ((ev_holds₂ p X hp).2 s tr).2.2 y (by
    obtain ⟨g, -, rfl⟩ := (hC y).1 m
    exact (_root_.map_ne_zero g).2 fun e => tr (e ▸ isAlgebraic_zero))
  obtain ⟨z, z1, z2⟩ := ((infinite_of_mem_nhds (0 : Qb p) (Metric.ball_mem_nhds 0 one_pos)).sdiff this).nonempty
  obtain ⟨-, -, -, -, h, -⟩ := dk.2.2.2.2.2
  obtain ⟨V, v, e⟩ := h z (mem_ball_zero_iff.1 z1)
  have := (mem_and_ev_eq_iff_valuation_sub_c_lt_one (Pl_Qb_iff_Pl_padic.1 v.1)).2 e
  exact ⟨V, v, fun g m => (V.valuation_le_one_iff _).1 (not_not.1 z2 _ ((hC _).2 ⟨g, m, rfl⟩) V ⟨Pl_Qb_iff_Pl_padic.1 v.1, this.1, this.2⟩).le⟩
end
variable {w : AbsoluteValue X.Ω ℝ} {D : Derivation (Qb p) X.Ω X.Ω} {L : IntermediateField (Qb p) X.Ω} {W : ResidueDisc₂ X.Ω} {s : X.Ω} {J : Subgroup X.Au}
theorem norm_coe_padicComplex_eq (a : Qb p) : ‖(a : ℂ_[p])‖ = ‖a‖ := PadicComplex.norm_extends p a
theorem u1_nr (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) (un : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J)
    (fs : ∀ g ∈ J, g s = s) (sV : ∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g s ∈ V) {π : Qb p} (π0 : π ≠ 0) : ∃ (b : X.Ω) (C : Finset X.Ω), (∀ g ∈ J, g b = b) ∧ (∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ W → b ∈ W) ∧ X.ev V b = 1 ∧
      (∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g ∉ J → g b ∈ C) ∧ ∀ᶠ z in 𝓝 (X.ev V t), ∀ Z ∈ X.PP t {z}, s ∈ Z ∧ ‖X.ev Z b ^ 2 - X.ev Z b‖ ≤ ‖π‖ ∧ (‖X.ev Z b - 1‖ < 1 → ‖X.ev Z s - X.ev V s‖ ≤ ‖π‖ ∧ ∀ y ∈ C, ‖X.ev Z y‖ < 1) := by
  classical
  obtain ⟨b, b1, b0, b2, b3⟩ := u1_sep hp ht le g v m un
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly ht b
  obtain ⟨q, q1, q2⟩ := u1_gl ht v m sV
  have key : ∀ y, (∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g y ∈ V ∧ (g ∈ J → X.ev V (g y) = 0)) → ∀ a : Qb p, a ≠ 0 → ∀ᶠ z in 𝓝 (X.ev V t), ∀ Z ∈ X.PP t {z}, y ∈ Z → ‖X.ev Z b‖ * ‖X.ev Z y‖ < ‖a‖ := fun y h a n =>
    (eventually_norm_lt_one_of_vanishing_on_fibre ht v m (f := X.c a⁻¹ * (b * y)) fun g o => by
      have k := mul_mem (b0 V v m g o) (h g o).1
      rw [map_mul, map_mul, (mem_Fx_insert_Cs_iff.1 o).2, place_ev_c_mul v _ k, place_ev_mul v (b0 V v m g o) (h g o).1]
      refine ⟨mul_mem (c_mem_valuationSubring v _) k, ?_⟩
      by_cases j : g ∈ J
      · simp [(h g o).2 j]
      · simp [b3 g o j]).mono fun z k Z u o => by
      have bZ : b ∈ Z := b0 Z u.1 u.2.1 1 (one_mem _)
      have := (k Z u).2
      rwa [place_ev_c_mul u.1 _ (mul_mem bZ o), place_ev_mul u.1 bZ o, norm_mul, norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 n)] at this
  have sub : ∀ y, (∀ g ∈ J, g y = y) → (∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g y ∈ V) → ∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g (y - X.c (X.ev V y)) ∈ V ∧ (g ∈ J → X.ev V (g (y - X.c (X.ev V y))) = 0) := fun y h k g o => by
    rw [map_sub, (mem_Fx_insert_Cs_iff.1 o).2, place_ev_sub v (k g o) (c_mem_valuationSubring v _), placeValue_const v]
    exact ⟨sub_mem (k g o) (c_mem_valuationSubring v _), fun j => by rw [h g j, sub_self]⟩
  have E3 : ∀ y ∈ C.erase b, ∀ᶠ z in 𝓝 (X.ev V t), ∀ Z ∈ X.PP t {z}, ‖X.ev Z b‖ * ‖X.ev Z y‖ < ‖(1 : Qb p)‖ := fun y o => by
    obtain ⟨u, a, rfl⟩ := (hC y).1 (Finset.mem_of_mem_erase o)
    exact (key (u b) (fun g k => ⟨b0 V v m (g * u) (mul_mem k a), fun j => b3 (g * u) (mul_mem k a) fun i => Finset.ne_of_mem_erase o (b1 u ((mul_mem_cancel_left j).1 i))⟩) 1 one_ne_zero).mono
      fun z k Z i => k Z i (b0 Z i.1 i.2.1 u a)
  refine ⟨b, C.erase b, b1, fun W w o => b0 W w o 1 (one_mem _), b2, fun g o n => Finset.mem_erase.2 ⟨fun e => one_ne_zero (b2.symm.trans (e ▸ b3 g o n :)), (hC _).2 ⟨g, o, rfl⟩⟩, ?_⟩
  filter_upwards [key _ (sub b b1 (b0 V v m)) π π0, key _ (sub s fs sV) π π0, (Finset.eventually_all _).2 E3, q.continuous.continuousAt.eventually_ne (q1 ▸ one_ne_zero : q.eval (X.ev V t) ≠ 0)] with z h1 h2 h3 h4 Z u
  have bZ : b ∈ Z := b0 Z u.1 u.2.1 1 (one_mem _)
  have a := aeval_mem_and_ev_aeval u.1 u.2.1 q
  have n : X.ev Z (aeval t q) ≠ 0 := by rw [a.2, show X.ev Z t = z from u.2.2]; exact h4
  have sZ : s ∈ Z := by
    have := (div_mem_and_ev_div u.1 (q2 Z u.1 u.2.1) a.1 n).1
    rwa [mul_div_cancel_left₀ _ fun e => n (by rw [e, place_ev_zero u.1])] at this
  replace h1 := h1 Z u (sub_mem bZ (c_mem_valuationSubring u.1 _))
  replace h2 := h2 Z u (sub_mem sZ (c_mem_valuationSubring u.1 _))
  rw [place_ev_sub u.1 bZ (c_mem_valuationSubring u.1 _), placeValue_const u.1, b2, ← norm_mul, mul_sub_one, ← sq] at h1
  rw [place_ev_sub u.1 sZ (c_mem_valuationSubring u.1 _), placeValue_const u.1] at h2
  exact ⟨sZ, h1.le, fun o => ⟨(le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_of_norm_sub_one_lt_one o)).trans h2.le, fun y i => (le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_of_norm_sub_one_lt_one o)).trans_lt ((h3 y i Z u).trans_eq norm_one)⟩⟩
variable (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) (un : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J) (rm : LiesOverDiscRim X t w)
  (dk : IsDiscParameter₂ w D L W s) (fL : ∀ a, (∀ g ∈ J, g a = a) → a ∈ L) (sP : ∀ U, PlaceLiesInLocalDisc p W U → U ∈ X.PP t Bᶜ)
include hp ht le g un rm dk fL sP
theorem u1_op {V : X.ValuationRings} (sV : PlaceLiesInLocalDisc p W V) {b : X.Ω} {C : Finset X.Ω} (b1 : ∀ g ∈ J, g b = b) (b0 : ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ W → b ∈ W) (b2 : X.ev V b = 1) (b3 : ∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), g ∉ J → g b ∈ C) :
    ∀ᶠ z in 𝓝 (X.ev V t), ∀ Z ∈ X.PP t {z}, (∀ y ∈ C, ‖X.ev Z y‖ < 1) → ∃ g ∈ J, PlaceLiesInLocalDisc p W (g • Z) := by
  obtain ⟨na, vc, z₀, r, r0, hr⟩ := rm
  have ct : ContinuousAt (fun z => max (w b) 1 ^ C.card / ‖r‖ * ‖X.ev V t - z‖) (X.ev V t) := by fun_prop
  filter_upwards [ct.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)] with z hz Z u o
  by_contra! N
  have n : t - X.c z ≠ 0 := fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, (sub_eq_zero.1 e).symm⟩)
  obtain ⟨β, hβ⟩ : ∃ β, β = ∏ y ∈ C, (b - X.c (X.ev Z y)) := ⟨_, rfl⟩
  have f : ∀ g ∈ J, g β = β := fun g j => by
    rw [hβ, map_prod]; exact Finset.prod_congr rfl fun y _ => by rw [map_sub, b1 g j, (mem_Fx_insert_Cs_iff.1 (le j)).2]
  have ev : ∀ U ∈ X.PP t Bᶜ, β ∈ U ∧ X.ev U β = ∏ y ∈ C, (X.ev U b - X.ev Z y) := fun U m => by
    have k := fun y (_ : y ∈ C) => sub_mem (b0 U m.1 m.2.1) (c_mem_valuationSubring m.1 (X.ev Z y))
    rw [hβ, place_ev_prod m.1 _ _ k]
    exact ⟨prod_mem k, Finset.prod_congr rfl fun y _ => by rw [place_ev_sub m.1 (b0 U m.1 m.2.1) (c_mem_valuationSubring m.1 _), placeValue_const m.1]⟩
  have et : ∀ U ∈ X.PP t Bᶜ, t - X.c z ∈ U ∧ X.ev U (t - X.c z) = X.ev U t - z := fun U m => ⟨sub_mem m.2.1 (c_mem_valuationSubring m.1 _), by rw [place_ev_sub m.1 m.2.1 (c_mem_valuationSubring m.1 _), placeValue_const m.1]⟩
  have rg : ∀ U, PlaceLiesInLocalDisc p W U → β / (t - X.c z) ∈ U := fun U a => by
    have m := sP U a
    by_cases e : X.ev U t = z
    · obtain ⟨γ, k, rfl⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 z).2 Z u U ⟨m.1, m.2.1, e⟩
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 n)), ← e]
      refine CurvesOverTowers.valuation_le_valuation_sub_ev hp ht le g m (un _ m) f ((ev_eq_zero_iff_valuation_lt_one m.1 (ev _ m).1).1 ((ev _ m).2.trans (Finset.prod_eq_zero (b3 _ (inv_mem k) fun j => N γ (inv_mem_iff.1 j) a) ?_)))
      rw [← ev_smul_apply_of_fixes_c u.1 (mem_Fx_insert_Cs_iff.1 k).2 (mem_smul_valuationSubring_iff_inv_apply_mem.1 (b0 _ m.1 m.2.1)), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, sub_self]
    · exact (div_mem_and_ev_div m.1 (ev U m).1 (et U m).1 ((et U m).2 ▸ sub_ne_zero.2 e)).1
  have l := u1_le vc dk sV (fL _ fun g j => by rw [map_div₀, f g j, map_sub, (mem_Fx_insert_Cs_iff.1 (le j)).1, (mem_Fx_insert_Cs_iff.1 (le j)).2]) rg
  have m := sP V sV
  have e := place_ev_mul m.1 (rg V sV) (et V m).1
  rw [div_mul_cancel₀ _ n, (ev V m).2, (et V m).2, b2] at e
  refine hz.not_ge (le_trans ?_ ((congrArg norm e).trans_le ?_))
  · rw [norm_prod]
    exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun y i => one_le_norm_of_norm_sub_one_lt_one (by simpa using o y i)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (l.trans ?_) (norm_nonneg _)
    rw [map_div₀, hr, hβ, map_prod]
    refine div_le_div₀ (by positivity) ?_ (norm_pos_iff.2 r0) le_sup_left
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => w.nonneg _) fun y i => CurveTowers.F.abv_sub_le_of_le_of_le na le_sup_left (((vc _).trans_le (o y i).le).trans le_sup_right)
theorem u1_sh (fB : B.Finite) (d : D s ≠ 0) (fs : ∀ g ∈ J, g s = s) : ∃ (c : AnnulusChart X) (M : CompletedChartRing c) (ε : M.A) (S : Set X.ValuationRings) (V : c.Y) (z r : Qb p), t = X.c z + X.c r * c.τ 0 ∧ c.ϖ = 0 ∧ V.1 ∈ c.Y0 ∧ V.1 ∈ S ∧ c.Y ⊆ X.PP t Bᶜ ∧
    (∀ U ∈ S, PlaceLiesInLocalDisc p W U) ∧ (∀ Z : c.Y, ((∃ g ∈ J, ∃ U ∈ S, Z.1 = g • U) → M.e Z ε = 1) ∧ ((¬ ∃ g ∈ J, ∃ U ∈ S, Z.1 = g • U) → M.e Z ε = 0)) ∧
    ∀ a ∈ L, (∀ U, PlaceLiesInLocalDisc p W U → a ∈ U) → ∃ A, ∀ (Z : c.Y), ∀ g ∈ J, ∀ U ∈ S, Z.1 = g • U → M.e Z A = X.ev U a := by
  obtain ⟨V, sV, vs⟩ := u1_pt dk hp ht d
  obtain ⟨v, m, vB⟩ := sP V sV
  obtain ⟨π, π0, π1⟩ := NormedField.exists_norm_lt_one (Qb p)
  obtain ⟨b, C, b1, b0, b2, b3, E⟩ := u1_nr hp ht le g v m (un V ⟨v, m, vB⟩) fs vs (norm_pos_iff.1 π0)
  obtain ⟨δ, e0, H⟩ := Metric.eventually_nhds_iff.1 (E.and ((u1_op hp ht le g un rm dk fL sP sV b1 b0 b2 b3).and (fB.isClosed.isOpen_compl.mem_nhds vB)))
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) e0
  obtain ⟨c, e, ϖ0, g1⟩ := rankOnePlace_chart ht (X.ev V t - r) (norm_pos_iff.1 r0) 1 rankOnePlace_un1
  obtain ⟨M⟩ := mo_holds₂ p X hp c
  have y0 : ∀ Z ∈ c.Y, Z ∈ X.PP t {X.ev Z t} := fun Z u => ⟨u.1, (mem_and_eval_affine_parameter e u.1 u.2.1).1, rfl⟩
  replace H := fun Z (u : Z ∈ c.Y) => H (y := X.ev Z t) (by
    rw [dist_eq_norm, (mem_and_eval_affine_parameter e u.1 u.2.1).2, show X.ev V t - r + r * X.ev Z (c.τ 0) - X.ev V t = r * (X.ev Z (c.τ 0) + -1) by ring, norm_mul]
    exact (mul_le_of_le_one_right r0.le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le u.2.2.2.1 (by simp)))).trans_lt r1)
  have yP : c.Y ⊆ X.PP t Bᶜ := fun Z u => ⟨u.1, (y0 Z u).2.1, (H Z u).2.2⟩
  have rb : ∀ f, (∀ g ∈ J, g f = f) → (∀ Z ∈ c.Y, f ∈ Z) → f ∈ c.Rb := fun f h k => ⟨fun Z u s j i => h s (un Z (yP (Y0_subset_Y u)) s (fixer_insert_eq_of_affine_parameter (norm_pos_iff.1 r0) e ▸ j) i), rankOnePlace_bd chart_maximumPrinciple_holds hp ϖ0 k ev_holds₂⟩
  have vY : V ∈ c.Y0 := by
    have k : c.τ 0 ∈ V := by
      have := mul_mem (c_mem_valuationSubring v r⁻¹) (sub_mem m (c_mem_valuationSubring v (X.ev V t - r)))
      rwa [sub_eq_iff_eq_add'.2 e, map_inv₀, inv_mul_cancel_left₀ ((_root_.map_ne_zero _).2 (norm_pos_iff.1 r0))] at this
    have : X.ev V (c.τ 0) = 1 := mul_left_cancel₀ (norm_pos_iff.1 r0) (by linear_combination -(mem_and_eval_affine_parameter e v k).2)
    exact ⟨v, k, by simp [this, AnnulusChart.Z, ϖ0, g1]⟩
  have eb := M.ej b (rb b b1 fun Z u => b0 Z u.1 (y0 Z u).2.1)
  obtain ⟨ε, i, n⟩ := exists_idempotent_near_approx_idempotent (x := M.j b) (norm_one_completion M).le ((M.nm _ _).2 fun Z => by
      rw [eb, norm_coe_padicComplex_eq]
      by_contra! l
      have k := ((H Z Z.2).1 Z (y0 Z Z.2)).2.1.trans_lt (π1.trans l)
      have q := IsUltrametricDist.norm_add_le_max (X.ev Z b ^ 2 - X.ev Z b) (X.ev Z b)
      rw [sub_add_cancel, max_eq_right k.le, norm_pow] at q
      nlinarith)
    ((M.nm _ _).2 fun Z => by rw [map_sub, map_pow, eb, coe_Qb_eq_algebraMap, ← map_pow, ← map_sub, ← coe_Qb_eq_algebraMap, norm_coe_padicComplex_eq]; exact ((H Z Z.2).1 Z (y0 Z Z.2)).2.1) π1
  have fx : ∀ f, (∀ g ∈ J, g f = f) → ∀ g ∈ J, ∀ U ∈ X.PP t Bᶜ, f ∈ U → X.ev (g • U) f = X.ev U f := fun f h g j U u k => by rw [← ev_smul_apply_of_fixes_c u.1 (mem_Fx_insert_Cs_iff.1 (le j)).2 k, h g j]
  have on : ∀ Z : c.Y, (∃ g ∈ J, ∃ U ∈ {U | PlaceLiesInLocalDisc p W U ∧ ‖X.ev U b - 1‖ < 1}, Z.1 = g • U) ↔ ‖X.ev Z b - 1‖ < 1 := fun Z => ⟨fun ⟨g, j, U, u, k⟩ => by
    rw [k, fx b b1 g j U (sP U u.1) (b0 U (sP U u.1).1 (sP U u.1).2.1)]; exact u.2, fun o => by
    obtain ⟨g, j, k⟩ := (H Z Z.2).2.1 Z (y0 Z Z.2) (((H Z Z.2).1 Z (y0 Z Z.2)).2.2 o).2
    exact ⟨g⁻¹, inv_mem j, _, ⟨k, by rwa [fx b b1 g j _ (yP Z.2) (b0 Z Z.2.1 (y0 Z Z.2).2.1)]⟩, (inv_smul_smul _ _).symm⟩⟩
  have ee : ∀ Z : c.Y, (‖X.ev Z b - 1‖ < 1 → M.e Z ε = 1) ∧ (¬ ‖X.ev Z b - 1‖ < 1 → M.e Z ε = 0) := fun Z => by
    have n := ((M.nm _ _).1 n Z).trans_lt π1
    rw [map_sub, eb] at n
    have i : M.e Z ε * (M.e Z ε - 1) = 0 := by rw [mul_sub_one, ← map_mul, ← sq, i, sub_self]
    refine ⟨fun o => sub_eq_zero.1 ((mul_eq_zero.1 i).resolve_left fun k => ?_), fun o => (mul_eq_zero.1 i).resolve_right fun k => o ?_⟩
    · rw [k, zero_sub, norm_neg, norm_coe_padicComplex_eq] at n; exact n.not_ge (one_le_norm_of_norm_sub_one_lt_one o)
    · rwa [sub_eq_zero.1 k, norm_sub_rev, ← map_one (algebraMap (Qb p) ℂ_[p]), coe_Qb_eq_algebraMap, ← map_sub, ← coe_Qb_eq_algebraMap, norm_coe_padicComplex_eq] at n
  refine ⟨c, M, ε, {U | PlaceLiesInLocalDisc p W U ∧ ‖X.ev U b - 1‖ < 1}, ⟨V, Y0_subset_Y vY⟩, _, r, e, ϖ0, vY, ⟨sV, by simp [b2]⟩, yP, fun _ u => u.1, fun Z => by rw [on]; exact ee Z, fun a aL ar => ?_⟩
  obtain ⟨μ, l⟩ := NormedField.exists_lt_norm (Qb p) (w a)
  have μ0 := norm_pos_iff.1 ((w.nonneg a).trans_lt l)
  have mA := u1_sc rm.2.1 dk aL ar μ0 l.le
  obtain ⟨A, hA⟩ := u1_lim M (fun Z y => (∃ g ∈ J, ∃ U ∈ {U | PlaceLiesInLocalDisc p W U ∧ ‖X.ev U b - 1‖ < 1}, Z.1 = g • U ∧ y = X.ev U (X.c μ⁻¹ * a)) ∨ ¬ ‖X.ev Z b - 1‖ < 1 ∧ y = 0) (fun Z => by
    by_cases o : ‖X.ev Z b - 1‖ < 1
    · obtain ⟨g, j, U, u, k⟩ := (on Z).2 o
      exact ⟨_, .inl ⟨g, j, U, u, k, rfl⟩⟩
    · exact ⟨0, .inr ⟨o, rfl⟩⟩) fun η h => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h π1
    obtain ⟨P, a', o, q⟩ := u1_ex dk sV d mA k
    have fP : ∀ g ∈ J, g (aeval s P) = aeval s P := fun g j => apply_eq_self_of_mem_adjoin (mem_Fx_insert_Cs_iff.2 ⟨fs g j, (mem_Fx_insert_Cs_iff.1 (le j)).2⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ s))
    refine ⟨ε * M.j (aeval s P), ?_⟩
    rintro Z _ (⟨g, j, U, u, z, rfl⟩ | ⟨z, rfl⟩)
    · have z1 := (on Z).1 ⟨g, j, U, u, z⟩
      have U1 := (sP U u.1).1
      have s1 := (u1_sz u.1 dk.2.2.2.2.2.fst).1
      have s2 := sub_mem s1 (c_mem_valuationSubring U1 (X.ev V s))
      have s3 := (((H Z Z.2).1 Z (y0 Z Z.2)).2.2 z1).1
      rw [z, fx s fs g j U (sP U u.1) s1] at s3
      rw [map_mul, (ee Z).1 z1, one_mul, M.ej _ (rb _ fP fun Z u => (aeval_mem_and_ev_aeval u.1 ((H Z u).1 Z (y0 Z u)).1 P).1), z, fx _ fP g j U (sP U u.1) (aeval_mem_and_ev_aeval U1 s1 P).1, ← coe_Qb_sub, norm_coe_padicComplex_eq, q,
        place_ev_add U1 (aeval_mem_and_ev_aeval U1 s1 P).1 (mul_mem (pow_mem s2 k) (u1_sz u.1 o).1), sub_add_cancel_left, norm_neg, place_ev_mul U1 (pow_mem s2 k) (u1_sz u.1 o).1, place_ev_pow U1 s2, place_ev_sub U1 s1 (c_mem_valuationSubring U1 _), placeValue_const U1, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (u1_l1 rm.2.1 dk u.1 o)).trans ((pow_le_pow_left₀ (norm_nonneg _) s3 k).trans hk.le)
    · simp [(ee Z).2 z, h.le]
  refine ⟨M.k μ * A, fun Z g j U u z => ?_⟩
  rw [map_mul, M.ek, hA Z _ (.inl ⟨g, j, U, u, z, rfl⟩), ← coe_Qb_mul, place_ev_c_mul (sP U u.1).1 _ (ar U u.1), mul_inv_cancel_left₀ μ0]
end ProPGrothendieck.SO.G
