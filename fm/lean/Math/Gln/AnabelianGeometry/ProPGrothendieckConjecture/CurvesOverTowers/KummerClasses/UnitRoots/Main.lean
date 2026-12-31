import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {X : ClosedCurveField p} {t b f : X.Ω} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p} {A : CurveWithCusps X} {η : ℕ → Qb p} {B : Set (Qb p)}
theorem l1_q (hp : p ≠ 2) {x : ℂ_[p]} (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  have s := (hasSum_nat_add_iff' 2).2 ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 x x h h).1
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [show exp x - 1 - x = _ from by simpa [Finset.sum_range_succ, sub_sub] using s.tsum_eq.symm]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (norm_smul_le _ _).trans ?_
  have v : padicValNat p (n + 2).factorial ≤ n := by have := ex_val hp (n := n + 2) (by omega); omega
  rw [ex_fac, norm_pow, pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul (pow_le_pow_right₀ p1 v) (pow_le_pow_left₀ (norm_nonneg _) h n) (by positivity) (by positivity)).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]))
theorem summable_mul_pow_of_tendsto_zero {a : ℕ → ℂ_[p]} (ta : Tendsto a atTop (𝓝 0)) {z : ℂ_[p]} (n : ‖z‖ ≤ 1) : Summable fun k => a k * z ^ k :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ squeeze_zero_norm (fun k => (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) n)))) (tendsto_zero_iff_norm_tendsto_zero.1 ta))
theorem l1_sd {a a' : ℕ → ℂ_[p]} (ta : Tendsto a atTop (𝓝 0)) (ta' : Tendsto a' atTop (𝓝 0)) {M : ℝ} (h : ∀ i, ‖a i - a' i‖ ≤ M) {z : ℂ_[p]} (n : ‖z‖ ≤ 1) : ‖ser a z - ser a' z‖ ≤ M := by
  rw [ser, ser, ← (summable_mul_pow_of_tendsto_zero ta n).tsum_sub (summable_mul_pow_of_tendsto_zero ta' n)]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by rw [← sub_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) n))).trans (h k)
theorem apply_eq_of_pow_eq_pow_mul_of_rootOfUnity {y : X.Ω} {N k : ℕ} (t0 : t ≠ 0) (e : y ^ N = t ^ k * f) {s : X.Au} (st : s t = t) {ν : X.Ω} (u : ν ^ N = 1) (a : s y = ν * y) : s f = f :=
  mul_left_cancel₀ (pow_ne_zero k t0) (by rw [← e, ← st, ← map_pow, ← map_mul, ← e, map_pow, a, mul_pow, u, one_mul])
theorem l1_cmp (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) (h : IsSheetOverDisc X t B J V ρ b) {w : X.Ω} {N : ℕ} (N0 : N ≠ 0) (wj : ∀ s ∈ J, s w = w)
    (u : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W.valuation (w ^ N) = 1) : X.ev V w ≠ 0 ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, w ∈ W ∧ ‖X.ev W w / X.ev V w - 1‖ < 1 ∧ ‖X.ev W w / X.ev V w - 1‖ ≤ ‖(X.ev W t - X.ev V t) / ρ‖ := by
  have u1 W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : W.valuation w = 1 := (pow_eq_one_iff_left N0).1 ((map_pow _ _ _).symm.trans (u W k))
  have c W k := (valuation_eq_one_iff_mem_and_ev_ne_zero (V := W) (And.left (And.left k))).1 (u1 W k)
  have n := (c V h.2.1).2
  have e W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : X.ev W (X.c (X.ev V w)⁻¹ * w) = X.ev W w / X.ev V w := by rw [place_ev_c_mul k.1.1 _ (c W k).1, inv_mul_eq_div]
  have j s (k : s ∈ J) : s (X.c (X.ev V w)⁻¹ * w) = X.c (X.ev V w)⁻¹ * w := by rw [map_mul, wj s k, (mem_Fx_insert_Cs_iff.1 (le k)).2]
  have m W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := mul_mem (c_mem_valuationSubring k.1.1 (X.ev V w)⁻¹) (c W k).1
  obtain ⟨δ, d, l⟩ := exists_lt_one_norm_ev_sub_one_le_on_sheet hp ht le h j (fun W k => by rw [map_mul, u1 W k, valuation_c_eq_one k.1.1 (inv_ne_zero n), one_mul]) (by rw [e _ h.2.1, div_self n])
  have e' W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (place_ev_sub k.1.1 (m W k) (one_mem _)).trans (congrArg _ (placeValue_one k.1.1))
  refine ⟨n, fun W k => ⟨(c W k).1, e W k ▸ (l W k).trans_lt d, ?_⟩⟩
  have := norm_ev_le_mul_of_ev_centre_eq_zero hp ht le g h (M := 1) (fun s k => by rw [map_sub, j s k, map_one]) (fun W k => ⟨sub_mem (m W k) (one_mem _), e' W k ▸ (l W k).trans d.le⟩) (by rw [e' _ h.2.1, e _ h.2.1, div_self n, sub_self]) W k
  rwa [e' W k, one_mul, e W k] at this
theorem allClassesExpand_of_sheet (hp : p ≠ 2) (h : A.IsDiscSheet₂ t V ρ b) : A.AllClassesExpandOnSheet t V (p ^ 2 * ρ) b := by
  have ⟨ht, hJ, v0, sh, cu⟩ := h
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have q1 := inv_lt_one_of_one_lt₀ p1
  have r0 := norm_pos_iff.2 sh.1
  have n1 : ‖p * ρ‖ = (p : ℝ)⁻¹ * ‖ρ‖ := by rw [norm_mul, norm_prime_padicAlgClosure]
  have n2 : p * ‖p ^ 2 * ρ‖ = ‖p * ρ‖ := by rw [n1, norm_mul, norm_pow, norm_prime_padicAlgClosure]; field_simp
  obtain ⟨s1, i1⟩ := Sh_and_Sp_subset_of_norm_le sh (r := p * ρ) (mul_ne_zero (NeZero.ne _) sh.1) (by rw [n1]; nlinarith)
  obtain ⟨s2, i2⟩ := Sh_and_Sp_subset_of_norm_le s1 (r := p ^ 2 * ρ) (mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) sh.1) (by rw [← n2]; nlinarith [norm_nonneg (p ^ 2 * ρ)])
  have h2 : A.IsDiscSheet₂ t V (p ^ 2 * ρ) b := ⟨ht, hJ, v0, s2, fun W w => cu W (i1 (i2 w))⟩
  refine ⟨h2, fun e he => ?_⟩
  obtain ⟨c, -, -, H⟩ := l1_ex hp (η := X.ζ) X.ep h he
  choose y f E o ei u using H
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  have le := l1_le hJ
  have E' := ex_holds₂ p ℂ_[p] hp norm_one.le
  have fj m s (j : s ∈ A.J) : s (f m) = f m := apply_eq_of_pow_eq_pow_mul_of_rootOfUnity t0 (E m) (mem_Fx_insert_Cs_iff.1 (le j)).1 (by rw [pow_right_comm, ← map_pow, (X.ep m).1.pow_eq_one, map_one, one_pow]) (ei m s j)
  have f0 m W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := norm_ne_zero_iff.1 ((s0_one (u m W w).2).trans_ne one_ne_zero)
  have f1 m W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(u m W w).1, f0 m W w⟩
  have lg {w : X.Ω} {N} (N0 : N ≠ 0) wj (u : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W.valuation (w ^ N) = 1) W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : ∃ x, ‖x‖ ≤ (p : ℝ)⁻¹ ∧ exp x = ((X.ev W w / X.ev V w : Qb p) : ℂ_[p]) := E'.2 _ (by
    have := ((l1_cmp hp ht le (l1_cs A).2 sh N0 wj u).2 W (i1 k)).2.2
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_one] at this
    refine this.trans ?_
    rw [norm_div, div_le_iff₀ r0, ← n1]; exact mem_closedBall_iff_norm.1 k.1.2.2)
  choose! ℓ ln le' using fun m => lg one_ne_zero (fj m) fun W w => (pow_one (f m)).symm ▸ f1 m W w
  simp only [o, div_one] at le'
  have np (m : ℕ) (x : ℂ_[p]) : ‖(p ^ m : ℕ) • x‖ = (p : ℝ)⁻¹ ^ m * ‖x‖ := by rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, padicComplex_norm_prime₄]
  have st m W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : ‖ℓ (m + 1) W - ℓ m W‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
    obtain ⟨d, hd⟩ := PadicInt.dvd_appr_sub_appr c m _ m.le_succ
    have y0 : y m ≠ 0 := fun z => by simpa [z, t0, NeZero.ne, show f m ≠ 0 from fun z => by simpa [z] using f1 m V sh.2.1] using (E m).symm
    have w : (y (m + 1) ^ p / y m / t ^ d) ^ p ^ m = f (m + 1) / f m := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_succ', E, E, Nat.eq_add_of_sub_eq (PadicInt.appr_mono c m.le_succ) hd]; field_simp; ring
    have w1 W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : W.valuation ((y (m + 1) ^ p / y m / t ^ d) ^ p ^ m) = 1 := by rw [w, map_div₀, f1 _ W k, f1 _ W k, div_one]
    obtain ⟨x, xn, xe⟩ := lg (NeZero.ne _) (fun s j => by
      have : X.ζ m ^ (e s).appr (m + 1) = X.ζ m ^ (e s).appr m := (compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep m).2 (by rw [l1_ap, ZMod.natCast_val, PadicInt.cast_toZModPow _ _ m.le_succ, natCast_appr_eq_toZModPow₂])
      rw [map_div₀, map_div₀, map_pow, map_pow, ei _ s j, ei _ s j, (mem_Fx_insert_Cs_iff.1 (le j)).1, mul_pow, pow_right_comm, ← map_pow, (X.ep m).2, ← map_pow, this, map_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero _).2 ((X.ep m).1.ne_zero (NeZero.ne _))))]) w1 W k
    have pw W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (place_ev_pow k.1.1 (mem_place_of_pow_mem (NeZero.ne (p ^ m)) ((valuation_eq_one_iff_mem_and_ev_ne_zero k.1.1).1 (w1 W k)).1) _).symm.trans ((congrArg _ w).trans (div_mem_and_ev_div k.1.1 (u _ W k).1 (u _ W k).1 (f0 m W k)).2)
    have xs := (IsUltrametricDist.norm_nsmul_le x (p ^ m)).trans xn
    have : exp (ℓ (m + 1) W) = exp (ℓ m W + (p ^ m : ℕ) • x) := by
      rw [(E'.1 _ _ (ln m W k) xs).2.2 (.all _ _), ← padicComplex_exp_pow_eq_exp_nsmul hp xn, xe, le' _ W k, le' _ W k]
      simp only [PadicComplex.coe_eq]
      rw [← map_pow, div_pow, pw W (i1 k), pw V sh.2.1, o, o, ← map_mul, div_one, div_one, mul_div_cancel₀ _ (f0 m W (i1 k))]
    have := (E'.1 _ _ (ln _ W k) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ln m W k) xs))).2.1.symm.trans (by rw [this, sub_self, norm_zero])
    rw [sub_eq_zero.1 (norm_eq_zero.1 this), add_sub_cancel_left, np, pow_succ]
    exact mul_le_mul_of_nonneg_left xn (by positivity)
  have mo {m n} (l : m ≤ n) : (p : ℝ)⁻¹ ^ n ≤ (p : ℝ)⁻¹ ^ m := pow_le_pow_of_le_one q0.le q1.le l
  have tri {x y z : ℂ_[p]} {ε} (a : ‖x - y‖ ≤ ε) (b : ‖y - z‖ ≤ ε) : ‖x - z‖ ≤ ε := sub_add_sub_cancel x y z ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have cs {m n} (l : m ≤ n) W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : ‖ℓ n W - ℓ m W‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
    induction l with
    | refl => simp
    | step l ih => exact tri ((st _ W k).trans (mo (Nat.succ_le_succ l))) ih
  have ap m W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : X.c (p ^ m)⁻¹ * (f m ^ p ^ m - 1) ∈ W ∧ ‖(X.ev W (X.c (p ^ m)⁻¹ * (f m ^ p ^ m - 1)) : ℂ_[p]) - ℓ m W‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
    have a := pow_mem (u m W (i1 k)).1 (p ^ m)
    have q := l1_q hp ((IsUltrametricDist.norm_nsmul_le _ (p ^ m)).trans (ln m W k))
    refine ⟨mul_mem (c_mem_valuationSubring k.1.1 _) (sub_mem a (one_mem _)), le_of_mul_le_mul_left ?_ (pow_pos q0 m)⟩
    rw [place_ev_c_mul k.1.1 _ (sub_mem a (one_mem _)), place_ev_sub k.1.1 a (one_mem _), place_ev_pow k.1.1 (u m W (i1 k)).1, placeValue_one k.1.1, ← np, smul_sub, nsmul_eq_mul, PadicComplex.coe_eq, map_mul, map_inv₀, map_pow, map_natCast, Nat.cast_pow,
      mul_inv_cancel_left₀ (pow_ne_zero _ (NeZero.ne _)), map_sub, map_pow, map_one, ← PadicComplex.coe_eq, ← le' m W k, padicComplex_exp_pow_eq_exp_nsmul hp (ln m W k)]
    rw [np, sq] at q
    exact q.trans (mul_le_mul (mul_le_of_le_one_right (by positivity) ((ln m W k).trans q1.le)) ((mul_le_mul_of_nonneg_left (ln m W k) (by positivity)).trans_eq (pow_succ _ m).symm) (by positivity) (by positivity))
  choose a an ta ae using fun m => (sheetFunctionsSeriesZerosUnits_holds p X hp A.J ⟨t, b, X.c (p ^ m)⁻¹ * (f m ^ p ^ m - 1), V, p * ρ⟩ ht le (l1_cs A).2 s1 (fun s j => by simp only [map_mul, map_sub, map_pow s, map_one, fj m s j, (mem_Fx_insert_Cs_iff.1 (le j)).2]) (p : ℝ)⁻¹ fun W k => ⟨(ap m W k).1, by
    have := tri (z := 0) ((ap m W k).2.trans ((mo (Nat.le_add_left 1 m)).trans_eq (pow_one _))) (by simpa using ln m W k)
    rwa [sub_zero, PadicComplex.coe_eq, norm_algebraMap'] at this⟩).exists
  have al m W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : ‖ser (a m) ((X.ev W t - X.ev V t) / (p * ρ) : Qb p) - ℓ m W‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := (congrArg (‖· - _‖) (ae m W k).symm).trans_le (ap m W k).2
  have ca {m n} (l : m ≤ n) := norm_coeff_sub_le_of_ser_sub_le (ta n) (ta m) (M := (p : ℝ)⁻¹ ^ (m + 1)) fun z k => by
    obtain ⟨W, w, rfl⟩ := exists_mem_sheet_ev_sub_div_eq s1 k
    exact tri ((al n W w).trans (mo (Nat.succ_le_succ l))) (tri (cs l W w) ((norm_sub_rev _ _).trans_le (al m W w)))
  have T := (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1)
  choose α hα using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => a n i) _ (fun N n l => (dist_eq_norm' _ _).trans_le (ca l i)) T)
  have aa N i : ‖α i - a N i‖ ≤ (p : ℝ)⁻¹ ^ (N + 1) := le_of_tendsto ((hα i).sub_const _).norm (eventually_atTop.2 ⟨N, fun n l => ca l i⟩)
  have tα : Tendsto α atTop (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε e => by
    obtain ⟨N, hN⟩ := (T.eventually_lt_const e).exists
    exact (NormedAddGroup.tendsto_nhds_zero.1 (ta N) ε e).mono fun i l => sub_add_cancel (α i) (a N i) ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((aa N i).trans_lt hN) l)
  have fi m W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V (p * ρ) b) : ‖ser α ((X.ev W t - X.ev V t) / (p * ρ) : Qb p) - ℓ m W‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) :=
    tri (l1_sd tα (ta m) (aa m) ((norm_algebraMap' ℂ_[p] (_ : Qb p)).trans_le (norm_ev_sub_div_le_one s1 k.1))) (al m W k)
  refine ⟨c, fun k => α k / ((p * ρ : Qb p) : ℂ_[p]) ^ k, ⟨?_, fun k => ?_⟩, h2, he, fun m => ⟨y m, f m, E m, o m, ei m, fun W w => ⟨(u m W (i1 (i2 w))).1, ?_⟩⟩⟩
  · refine div_eq_zero_iff.2 (.inl (norm_le_zero_iff.1 (ge_of_tendsto' T fun m => ?_)))
    have := fi m V s1.2.1
    rwa [norm_eq_zero.1 ((exp_norm ex_holds₂ hp norm_one.le (ln m V s1.2.1)).symm.trans (by simp [le' m V s1.2.1, o, PadicComplex.coe_eq])), sub_zero, ser, tsum_eq_single 0 fun k n => by simp [n], pow_zero, mul_one] at this
  · rw [n2, norm_div, norm_pow, PadicComplex.coe_eq, norm_algebraMap', div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 s1.1))]
    exact (le_of_tendsto' (hα k).norm fun n => an n k).trans q1.le
  · have := fi m W (i2 w)
    rw [show ser α _ = ser (fun k => α k / ((p * ρ : Qb p) : ℂ_[p]) ^ k) (X.ev W t) from tsum_congr fun k => by simp only [v0, sub_zero, PadicComplex.coe_eq, map_div₀, div_pow]; ring] at this
    beta_reduce
    rw [← le' m W (i2 w), (E'.1 _ _ (ln m W (i2 w)) (by simpa using tri (z := 0) (this.trans ((mo (Nat.le_add_left 1 m)).trans_eq (pow_one _))) (by simpa using ln m W (i2 w)))).2.1, norm_sub_rev, ← le_div_iff₀ (by positivity), one_div, ← inv_pow]
    exact this
theorem l1_holds : L1 := fun _ _ _ hp _ _ _ _ _ h => ⟨allClassesExpand_of_sheet hp h, fun _ _ _ _ z hf => ⟨l1_ex hp z h hf, fun _ _ k => l1_z z k⟩⟩
end ProPGrothendieck.CurvesOverTowers
