import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.SheetTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.MaximumPrinciple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.ClearingPolesOffSheet

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Polynomial Metric Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t b f : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings} {ρ : Qb p}
theorem norm_coeff_le_of_norm_eval_le (g : (Qb p)[X]) {M : ℝ} (h : ∀ z, ‖z‖ ≤ 1 → ‖g.eval z‖ ≤ M) (i : ℕ) : ‖g.coeff i‖ ≤ M := by
  obtain ⟨z, z1, k⟩ := exists_generic_point_on_circle g.roots.finite_toSet 0 one_ne_zero
  rw [sub_zero, norm_one] at z1
  simpa [z1] using (gauss_norm_coeff_mul_pow_le_norm_eval_of_generic g z (fun a m => by rw [k a m, z1, norm_one]; exact le_max_left _ _) i).trans (h z z1.le)
theorem norm_ser_sub_eval_le {a : ℕ → ℂ_[p]} (ta : Tendsto a atTop (𝓝 0)) (g : (Qb p)[X]) {M : ℝ} (h : ∀ i, ‖a i - g.coeff i‖ ≤ M) {z : Qb p} (n : ‖z‖ ≤ 1) : ‖ser a z - g.eval z‖ ≤ M := by
  have nz i : ‖(z : ℂ_[p]) ^ i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((norm_algebraMap' ℂ_[p] z).trans_le n)
  have s : Summable fun k => a k * (z : ℂ_[p]) ^ k := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ squeeze_zero_norm (fun k => (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (nz k))) (tendsto_zero_iff_norm_tendsto_zero.1 ta))
  have e : HasSum (fun k => (g.coeff k : ℂ_[p]) * (z : ℂ_[p]) ^ k) (g.eval z : Qb p) := by
    simp only [eval_eq_sum, sum_def, PadicComplex.coe_eq, map_sum, map_mul, map_pow]
    exact hasSum_sum_of_ne_finset_zero fun k m => by rw [notMem_support_iff.1 m]; simp
  rw [ser, ← (s.hasSum.sub e).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by rw [← sub_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nz k)).trans (h k)
theorem exists_polynomial_norm_sub_coeff_le {a : ℕ → ℂ_[p]} (ta : Tendsto a atTop (𝓝 0)) {ε : ℝ} (e : 0 < ε) : ∃ g : (Qb p)[X], ∀ i, ‖a i - g.coeff i‖ ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ta ε e
  choose c hc using fun i => UniformSpace.Completion.denseRange_coe.exists_dist_lt (a i) e
  refine ⟨PowerSeries.trunc N (.mk c), fun i => ?_⟩
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_mk, ← dist_eq_norm]
  split_ifs with l
  · exact (hc i).le
  · exact (hN i (not_lt.1 l)).le
theorem norm_coeff_sub_le_of_ser_sub_le {a a' : ℕ → ℂ_[p]} (ta : Tendsto a atTop (𝓝 0)) (ta' : Tendsto a' atTop (𝓝 0)) {M : ℝ} (h : ∀ z : Qb p, ‖z‖ ≤ 1 → ‖ser a z - ser a' z‖ ≤ M) (i : ℕ) : ‖a i - a' i‖ ≤ M := le_of_forall_gt_imp_ge_of_dense fun ε l => by
  have e := ((norm_nonneg _).trans (h 0 (by simp))).trans_lt l
  obtain ⟨g, hg⟩ := exists_polynomial_norm_sub_coeff_le ta e
  obtain ⟨g', hg'⟩ := exists_polynomial_norm_sub_coeff_le ta' e
  have tri {x y u v : ℂ_[p]} (a : ‖x - u‖ ≤ ε) (b : ‖u - v‖ ≤ ε) (c : ‖y - v‖ ≤ ε) : ‖x - y‖ ≤ ε := by
    simp only [← dist_eq_norm] at *
    exact (IsUltrametricDist.dist_triangle_max _ u _).trans (max_le a ((IsUltrametricDist.dist_triangle_max _ v _).trans (max_le b (dist_comm y v ▸ c))))
  have := norm_coeff_le_of_norm_eval_le (g - g') (M := ε) (fun z n => by
    rw [eval_sub, ← norm_algebraMap' ℂ_[p], map_sub]
    exact tri ((norm_sub_rev _ _).trans_le (norm_ser_sub_eval_le ta g hg n)) ((h z n).trans l.le) ((norm_sub_rev _ _).trans_le (norm_ser_sub_eval_le ta' g' hg' n))) i
  rw [coeff_sub, ← norm_algebraMap' ℂ_[p], map_sub] at this
  exact tri (hg i) this (hg' i)
variable (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (h : IsSheetOverDisc X t B J V ρ b)
include h in
theorem exists_mem_sheet_ev_sub_div_eq {z : Qb p} (n : ‖z‖ ≤ 1) : ∃ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, (X.ev W t - X.ev V t) / ρ = z := by
  obtain ⟨W, m, e⟩ := (h.2.2.2.1 (X.ev V t + ρ * z) (by simpa using mul_le_of_le_one_right (norm_nonneg _) n)).2.1
  exact ⟨W, m, by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ h.1]⟩
include h in
theorem norm_ev_sub_div_le_one {W} (m : W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖)) : ‖(X.ev W t - X.ev V t) / ρ‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 h.1)]; exact mem_closedBall_iff_norm.1 m.2.2
include hp ht h
theorem exists_lt_one_norm_ev_sq_sub_le : ∃ δ < (1 : ℝ), ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), ‖X.ev W b ^ 2 - X.ev W b‖ ≤ δ := by
  have e W (w : W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖)) : X.ev W (b ^ 2 - b) = X.ev W b ^ 2 - X.ev W b := by rw [place_ev_sub w.1 (pow_mem (s0_val h _ w).1 2) (s0_val h _ w).1, place_ev_pow w.1 (s0_val h _ w).1]
  obtain ⟨U, u, -, k⟩ := exists_norm_eval_max_on_circle hp ht h.1 (f := b ^ 2 - b) fun W w => sub_mem (pow_mem (s0_val h _ w).1 2) (s0_val h _ w).1
  refine ⟨_, ?_, fun W w => e W w ▸ k W w⟩
  rw [e U u, sq, ← mul_sub_one, norm_mul]
  rcases (s0_val h _ u).2 with l | l
  · rwa [norm_sub_rev, norm_sub_eq_one_of_norm_lt_one norm_one l, mul_one]
  · rwa [s0_one l, one_mul]
theorem exists_fixed_function_approx_on_sheet (fj : ∀ s ∈ J, s f = f) (m : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), f ∈ W) {ε : ℝ} (e : 0 < ε) :
    ∃ F, (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s F = F) ∧ (∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), F ∈ W) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W f - X.ev W F‖ ≤ ε := by
  classical
  obtain ⟨W0, -, -, hK⟩ := exists_norm_eval_max_on_circle hp ht h.1 m
  set K := ‖X.ev W0 f‖
  obtain ⟨δ', d', hd'⟩ := exists_lt_one_norm_ev_sq_sub_le hp ht h
  set δ := max δ' 0
  have d : δ < 1 := max_lt d' one_pos
  have d0 : 0 ≤ δ := le_max_right _ _
  have hd : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), ‖X.ev W b‖ * ‖1 - X.ev W b‖ ≤ δ := fun W w => by
    rw [norm_sub_rev, ← norm_mul, mul_sub_one, ← sq]; exact (hd' W w).trans (le_max_left _ _)
  have u1 : ∀ y : Qb p, ‖y‖ < 1 → ‖1 - y‖ = 1 := fun y l => by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact l.ne'), norm_neg, norm_one, max_eq_left l.le]
  obtain ⟨n, hn⟩ := exists_mul_pow_le_of_lt_one (K := K) d0 d e
  let y := f * (1 - (1 - b ^ n) ^ n)
  have m1 := fun W (w : W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖)) => sub_mem (one_mem W) (pow_mem (s0_val h _ w).1 n)
  have m2 := fun W w => sub_mem (one_mem W) (pow_mem (m1 W w) n)
  have ym : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), y ∈ W := fun W w => mul_mem (m W w) (m2 W w)
  have ye : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), X.ev W y = X.ev W f * (1 - (1 - X.ev W b ^ n) ^ n) := fun W w => by
    rw [place_ev_mul w.1 (m W w) (m2 W w), place_ev_sub w.1 (one_mem _) (pow_mem (m1 W w) n), place_ev_pow w.1 (m1 W w), place_ev_sub w.1 (one_mem _) (pow_mem (s0_val h _ w).1 n),
      place_ev_pow w.1 (s0_val h _ w).1, placeValue_one w.1]
  have ys : ∀ s : X.Au, s f = f → s b = b → s y = y := fun s k l => by simp only [y, map_mul, map_sub, map_pow, map_one, k, l]
  have mk : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), ∀ x : Qb p, ‖x‖ ≤ δ ^ n → ‖X.ev W f * x‖ ≤ ε := fun W w x l => by
    rw [norm_mul]; exact (mul_le_mul (hK W w) l (norm_nonneg _) ((norm_nonneg _).trans (hK W w))).trans hn
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly ht y
  have pm : ∀ s : X.Au, (∀ x ∈ C, s x ∈ C) → s (∑ x ∈ C, x) = ∑ x ∈ C, x := fun s k => by
    have : C.image s = C := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 k) (by rw [Finset.card_image_of_injective _ s.injective])
    rw [map_sum, ← Finset.sum_image (f := fun x => x) s.injective.injOn, this]
  have cm : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), ∀ x ∈ C, x ∈ W := fun W w x a => by
    obtain ⟨s, k, rfl⟩ := (hC x).1 a
    simpa using (apply_mem_smul_valuationSubring_iff (s := s)).2 (ym _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem k) w))
  refine ⟨∑ x ∈ C, x, fun s k => pm s fun x a => ?_, fun W w => sum_mem (cm W w), fun W sp => ?_⟩
  · obtain ⟨g, l, rfl⟩ := (hC x).1 a
    exact (hC _).2 ⟨s * g, mul_mem k l, rfl⟩
  have w := sp.1
  have yC : y ∈ C := (hC _).2 ⟨1, one_mem _, rfl⟩
  rw [place_ev_sum w.1 _ _ (cm W w), ← Finset.add_sum_erase _ _ yC, ← sub_sub, sub_eq_add_neg]
  refine norm_add_le_of_norm_le₂ ?_ ?_
  · rw [ye W w, ← mul_one_sub, sub_sub_cancel]
    refine mk W w _ ?_
    have := hd W w
    have k := u1 _ ((norm_sub_rev _ _).trans_lt sp.2)
    rw [sub_sub_cancel] at k
    rw [k, one_mul] at this
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_pow_le₂ d.le this n) n
  rw [norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e.le fun x a => ?_
  obtain ⟨ne, a⟩ := Finset.mem_erase.1 a
  obtain ⟨s, k, rfl⟩ := (hC x).1 a
  have w' : s⁻¹ • W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖) := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem k) w
  have := ev_smul_apply_of_fixes_c w'.1 (mem_Fx_insert_Cs_iff.1 k).2 (ym _ w')
  rw [smul_inv_smul] at this
  rw [this, ye _ w']
  refine mk _ w' _ (norm_one_sub_pow_le₂ (pow_le_one₀ d0 d.le) ?_ n)
  have l := (s0_val h _ w').2.resolve_right fun l => by
    have j : s ∈ J := h.2.2.2.2 s k _ ⟨w', l⟩ (by rwa [smul_inv_smul])
    exact ne (ys s (fj s j) (h.2.2.1 s j))
  have := hd _ w'
  rw [u1 _ l, mul_one] at this
  rw [sub_sub_cancel, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) this n
theorem exists_polynomial_approx_on_sheet₂ (fj : ∀ s ∈ J, s f = f) (m : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), f ∈ W) {ε : ℝ} (e : 0 < ε) : ∃ g : (Qb p)[X], ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W f - g.eval ((X.ev W t - X.ev V t) / ρ)‖ ≤ ε := by
  obtain ⟨F, F1, F2, F4⟩ := exists_fixed_function_approx_on_sheet hp ht h fj m e
  obtain ⟨c, ec, z, g⟩ := rankOnePlace_chart ht (X.ev V t) h.1 1 rankOnePlace_un1
  have eT : c.τ 0 = X.c ρ⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' ec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h.1, map_one, one_mul]
  obtain ⟨u, -, u2⟩ := exists_polynomial_approx_on_disc hp z g (fixer_insert_eq_of_affine_parameter h.1 ec ▸ F1) (fun W w => F2 W ⟨w.1, (mem_and_eval_affine_parameter ec w.1 w.2.1).1, by
    rw [(mem_and_eval_affine_parameter ec w.1 w.2.1).2]; simpa using mul_le_of_le_one_right (norm_nonneg _) w.2.2.2.1⟩) e
  refine ⟨u, fun W m => ?_⟩
  have a := sub_mem m.1.2.1 (c_mem_valuationSubring m.1.1 (X.ev V t))
  have k : X.ev W (c.τ 0) = (X.ev W t - X.ev V t) / ρ := by rw [eT, place_ev_c_mul m.1.1 _ a, place_ev_sub m.1.1 m.1.2.1 (c_mem_valuationSubring m.1.1 _), placeValue_const m.1.1, inv_mul_eq_div]
  have := norm_add_le_of_norm_le₂ (F4 W m) (u2 W ⟨m.1.1, eT ▸ mul_mem (c_mem_valuationSubring m.1.1 _) a, by simp [z], k ▸ norm_ev_sub_div_le_one h m.1, by simp [g]⟩)
  rwa [sub_add_sub_cancel, k] at this
theorem exists_polynomial_approx_on_sheet (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (fj : ∀ s ∈ J, s f = f) {M : ℝ} (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W ∧ ‖X.ev W f‖ ≤ M) {ε : ℝ} (e : 0 < ε) :
    ∃ g : (Qb p)[X], ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W f - g.eval ((X.ev W t - X.ev V t) / ρ)‖ ≤ ε := by
  by_cases f0 : f = 0
  · exact ⟨0, fun W w => by simp [f0, place_ev_zero w.1.1, e.le]⟩
  have M0 := (norm_nonneg _).trans (m V h.2.1).2
  obtain ⟨q, qj, -, qm, q1⟩ := exists_clearing_poles_off_sheet hp ht hJ h (Δ := ⊥) f0 (by simp) fun W w => (m W w).1
  obtain ⟨P, hP⟩ := exists_polynomial_approx_on_sheet₂ hp ht h (f := q * f) (fun s k => by rw [map_mul, qj s k, fj s k]) (fun W w => (qm W w).2) e
  obtain ⟨Q, hQ⟩ := exists_polynomial_approx_on_sheet₂ hp ht h qj (fun W w => (qm W w).1) (ε := min (ε / (M + 1)) 2⁻¹) (by positivity)
  have k W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : Q.eval ((X.ev W t - X.ev V t) / ρ) ≠ 0 ∧ ‖X.ev W f - P.eval ((X.ev W t - X.ev V t) / ρ) / Q.eval ((X.ev W t - X.ev V t) / ρ)‖ ≤ ε := by
    have a := hP W w
    have c := hQ W w
    have n := norm_sub_eq_one_of_norm_lt_one (q1 W w) ((c.trans (min_le_right _ _)).trans_lt two_inv_lt_one)
    rw [sub_sub_cancel] at n
    have n0 := norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)
    rw [place_ev_mul w.1.1 (qm W w.1).1 (m W w).1] at a
    refine ⟨n0, ?_⟩
    rw [sub_div' n0, norm_div, n, div_one, ← sub_add_sub_cancel _ (X.ev W q * X.ev W f), mul_comm _ (X.ev W f), ← mul_sub]
    refine norm_add_le_of_norm_le₂ ?_ (mul_comm (X.ev W f) _ ▸ a)
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul ((m W w).2.trans (le_add_of_nonneg_right zero_le_one)) (c.trans (min_le_left _ _)) (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
  have Q0 : Q ≠ 0 := fun z => (k V h.2.1).1 (by simp [z])
  have l := inv_ne_zero (leadingCoeff_ne_zero.2 Q0)
  have ev z : (P * C Q.leadingCoeff⁻¹).eval z / (Q * C Q.leadingCoeff⁻¹).eval z = P.eval z / Q.eval z := by rw [eval_mul, eval_mul, eval_C, mul_div_mul_right _ _ l]
  obtain ⟨g, -, hg⟩ := exists_polynomial_approx_div_on_closedBall (P := P * C Q.leadingCoeff⁻¹) (K := ε + M) (monic_mul_leadingCoeff_inv Q0) (fun z n => by
    obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h n; simpa [Q0] using (k W w).1) (fun z n => by
    obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h n; rw [ev, add_comm]; exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (m W w).2 (k W w).2)) e
  exact ⟨g, fun W w => by have := hg _ (norm_ev_sub_div_le_one h w.1); rw [ev] at this; simpa only [sub_add_sub_cancel] using norm_add_le_of_norm_le₂ (k W w).2 this⟩
omit hp ht h
theorem sheetFunctionsSeriesZerosUnits_holds : SheetFunctionsSeriesZerosUnits := by
  intro p _ X hp H v ht hH _ h fj M m
  choose g hg using fun n : ℕ => exists_polynomial_approx_on_sheet hp ht h hH fj m (ε := 1 / (n + 1)) Nat.one_div_pos_of_nat
  have cs {N n : ℕ} (l : N ≤ n) i : ‖((g n).coeff i : ℂ_[p]) - (g N).coeff i‖ ≤ 1 / (N + 1) := by
    have := norm_coeff_le_of_norm_eval_le (g n - g N) (M := 1 / (N + 1)) (fun z n => by
      obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h n
      rw [eval_sub, ← sub_add_sub_cancel _ (X.ev W v.y)]
      exact norm_add_le_of_norm_le₂ ((norm_sub_rev _ _).trans_le ((hg _ W w).trans (Nat.one_div_le_one_div l))) (hg N W w)) i
    rwa [coeff_sub, ← norm_algebraMap' ℂ_[p], map_sub] at this
  choose a ha using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => ((g n).coeff i : ℂ_[p])) _ (fun N n l => (dist_eq_norm' _ _).trans_le (cs l i)) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ap N i : ‖a i - (g N).coeff i‖ ≤ 1 / (N + 1) := le_of_tendsto ((ha i).sub_const _).norm (eventually_atTop.2 ⟨N, fun n l => cs l i⟩)
  have ta : Tendsto a atTop (𝓝 0) := Metric.tendsto_atTop.2 fun ε e => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt e
    exact ⟨(g N).natDegree + 1, fun i l => lt_of_le_of_lt (by simpa [coeff_eq_zero_of_natDegree_lt l] using ap N i) hN⟩
  have ev W (w : W ∈ v.P) : (X.ev W v.y : ℂ_[p]) = ser a (v.S W) := eq_of_forall_dist_le fun ε e => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt e
    have := hg N W w
    rw [← norm_algebraMap' ℂ_[p], map_sub, ← dist_eq_norm] at this
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans ((max_le this ((dist_eq_norm' _ _).trans_le (norm_ser_sub_eval_le ta _ (ap N) (norm_ev_sub_div_le_one h w.1)))).trans hN.le)
  refine ⟨a, ⟨fun k => by
    simpa using norm_coeff_sub_le_of_ser_sub_le ta (a' := 0) tendsto_const_nhds (M := M) (fun z n => by
      obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h n
      rw [show ser 0 _ = 0 by simp [ser], sub_zero]; exact ((congrArg _ (ev W w).symm).trans (norm_algebraMap' ℂ_[p] (X.ev W v.y))).trans_le (m W w).2) k, ta, ev⟩, fun a' ⟨_, ta', ev'⟩ => funext fun k => ?_⟩
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (norm_coeff_sub_le_of_ser_sub_le ta' ta (fun z n => by
    obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq h n
    exact norm_le_zero_iff.2 (sub_eq_zero.2 ((ev' W w).symm.trans (ev W w)))) k))
end ProPGrothendieck.CurvesOverTowers
