import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.EndpointUnits
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Gln.GaussianModel.AllRanks.TestFunctions.Families
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks Grand.Limit FormsAsCovers.Graph MeasureTheory Filter Topology Finset
variable {n M : ℕ} {c : Chain n} {s y y' : ℝ} {φ ψ : Test (Fin n) ℝ} {g : GL (Fin n) ℝ} {x : Fin n → 𝔸}

def up : GL (Fin n) ℝ →* GL (Fin n) 𝔸 := .mk' (joinGL · 1) fun _ _ => by simp [joinGL_mul]

@[fun_prop] theorem continuous_up : Continuous (up (n := n)) := continuous_joinGL continuous_id continuous_const

open Matrix in
theorem up_mulVec (g : GL (Fin n) ℝ) (x) : (up g).1 *ᵥ x = fun i => ((g.1 *ᵥ fun j => (x j).1) i, (x i).2) :=
  (joinGL_mulVec g 1 x).trans (by rw [Units.val_one, one_mulVec]; rfl)

theorem level_up (h : φ.level ∣ M) : (up g • φ).level ∣ M := (Test.level_act_dvd (by simp [up]) φ).trans h

abbrev Tri (c : Chain n) (g : GL (Fin n) ℝ) : Prop := Standard ((up g)⁻¹ • c)

theorem tendsto_up (φ : Test (Fin n) ℝ) (k) : Tendsto (fun g : GL (Fin n) ℝ => (up g • φ - φ).seminorm k) (𝓝 1) (𝓝 0) := by
  obtain ⟨K, a, b⟩ := exists_compact_mem_nhds (1 : GL (Fin n) 𝔸)
  obtain ⟨N, h⟩ := Test.steady_act φ a
  exact ((h.comp (f := id) (le_principal_iff.2 b)).tendsto (ψ := φ) (fun x => Continuous.tendsto' (f := fun g : GL (Fin n) 𝔸 => φ (g⁻¹.1.mulVec x))
    (φ.continuous.comp (Units.continuous_coe_inv.matrix_mulVec continuous_const)) _ _ (by simp)) k).comp (continuous_up.tendsto' 1 1 (map_one _))

def Early (c : Chain n) (s : ℝ) (M : ℕ) (y : ℝ) : Prop := ∀ f : Test (Fin n) ℝ, f.level ∣ M → (∀ x, 0 ≤ f x) → f 0 * y ≤ c.upto s f

theorem upto_mono {a b} (p : ∀ x, 0 ≤ φ x) (l : a ≤ b) : c.upto a φ ≤ c.upto b φ := sub_nonneg.1 (c.upto_sub l φ ▸ integral_nonneg p)

theorem scale_le (h : IsBall c.fwd.1 s) (z : M ≠ 0) : c.fwd.scale M s ≤ s := by
  obtain ⟨p, pp, a, b⟩ := h.2
  induction M using induction_on_primes with
  | zero => exact (z rfl).elim
  | one => simp
  | prime_mul q m qq ih =>
    have z := right_ne_zero_of_mul z
    rw [Nat.cast_mul, c.fwd.scale_mul (mod_cast qq.ne_zero) (mod_cast z)]
    exact (OrderIso.monotone _ (ih z)).trans ((em (p ∣ q)).elim (fun d => (Nat.prime_dvd_prime_iff_eq pp qq).1 d ▸ a) (b q · |>.le))

theorem Early.level (h : Early c s 1 y) (z : M ≠ 0) (le : c.fwd.scale M s ≤ s) : Early c s M (y - c.anomaly M) := fun f l p => by
  have z' : (M : ℚ) ≠ 0 := mod_cast z
  have q (x) : 0 ≤ shrink M f x := shrink_apply z' f x ▸ p _
  have a := h (.cell ((shrink M f).slice 0) 0 1) (by simp) fun x => by rw [Test.cell_apply _ _ one_ne_zero]; split_ifs; exacts [q _, le_rfl]
  have e : Test.cell ((shrink M f).slice 0) 0 1 0 = f 0 := by simp [Test.cell_apply, shrink_apply z']
  have b : 0 ≤ c.upto s (shrink M f - .cell ((shrink M f).slice 0) 0 1) := by
    rw [c.upto_of_zero (by simp [e, shrink_apply z'])]
    refine integral_nonneg fun x => sub_nonneg.2 ?_
    rw [Test.cell_apply _ _ one_ne_zero]
    split_ifs with m
    · simp only [Test.slice_apply, shrink_apply z']
      exact ((Test.hasLevel_iff.2 ⟨z, l⟩).periodic (by simp) (by simpa using smul_mem_lattice M m)).ge
    · exact q x
  rw [map_sub, c.upto_shrink z'] at b
  rw [e] at a
  linarith [upto_mono (c := c) p le]

theorem Born.mean (h : Born c n s) (l : φ.level ∣ 1) (e : ∀ x, φ (-x) = φ x) (d : ∀ ξ, 0 ≤ Test.mirror φ ξ) (b) :
    (∫ x, φ x) * ∫ x, cube n x ∂c.fwd.green s b ≤ (∫ x, cube n x) * ∫ x, φ x ∂c.fwd.green s b := by
  have key (f : ℝ → ℝ) (z : f 0 = 0) (u) : ∫ x, f (φ u) * cube n (x - u) ∂c.fwd.green s b = f (φ u) * ∫ x, cube n x ∂c.fwd.green s b := by
    by_cases e : φ u = 0
    · simp [e, z]
    rw [integral_const_mul, cube, h.congr isEvenBump_chi isEvenBump_chi isEvenBump_chi tile_chi tile_chi
      (integral_iff.2 (by simpa using (Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩).support e)) integral_zero' (by omega)]; simp
  have i : Integrable (fun z : _ × _ => φ z.2 * cube n (z.1 - z.2)) ((c.fwd.green s b).prod volume) :=
    (integrable_prod_iff' (Continuous.aestronglyMeasurable (by fun_prop))).2 ⟨.of_forall fun u => (c.fwd.integrable (Test.translate u (cube n)) s b).const_mul (φ u), by
      simpa only [norm_mul, Real.norm_of_nonneg (cube_nonneg _), key _ norm_zero] using φ.integrable.norm.mul_const _⟩
  have j : Integrable (fun z : _ × _ => cube n z.2 * φ (z.1 - z.2)) ((c.fwd.green s b).prod volume) := by
    simpa [Function.comp_def, mul_comm] using ((MeasurePreserving.id (c.fwd.green s b)).skew_product (g := fun x v => x - v) (μc := volume) (μd := volume)
      (continuous_fst.sub continuous_snd).measurable (.of_forall fun x => Measure.map_sub_left_eq_self _ x)).integrable_comp_of_integrable i
  calc _ = ∫ u, ∫ x, φ u * cube n (x - u) ∂c.fwd.green s b := by simp only [← integral_mul_const]; exact congrArg _ (funext (key id rfl · |>.symm))
    _ = ∫ v, ∫ x, cube n v * φ (x - v) ∂c.fwd.green s b := by
      rw [← integral_integral_swap (f := fun x u => φ u * cube n (x - u)) i, ← integral_integral_swap (f := fun x v => cube n v * φ (x - v)) j]
      congr with x; rw [← integral_sub_left_eq_self _ _ x]; simp [mul_comm]
    _ ≤ _ := by
      rw [← integral_mul_const]
      refine integral_mono j.integral_prod_right ((cube n).integrable.mul_const _) fun v => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.1 ((translate_le e d v).trans_eq green_sub)) (cube_nonneg v)

def Split (c : Chain n) (y y' : ℝ) : Prop := ∃ s, Early c s 1 y ∧ Early c.mirror (-s) 1 y' ∧ ∀ M : ℕ, M ≠ 0 → c.fwd.scale M s ≤ s

theorem Split.mono {a b} : Split c y y' → a ≤ y → b ≤ y' → Split c a b
  | ⟨s, p, q, r⟩, l, m => ⟨s, fun f d z => (mul_le_mul_of_nonneg_left l (z 0)).trans (p f d z), fun f d z => (mul_le_mul_of_nonneg_left m (z 0)).trans (q f d z), r⟩

theorem splitProductTest_zero {k} : splitProductTest n k chi (narrow 1) 0 = 1 := by
  rw [splitProductTest_apply isEvenBump_chi (isEvenBump_narrow one_pos)]
  exact prod_eq_one fun i _ => by split_ifs <;> simp [lift, narrow_zero]

@[simp] theorem slabDiff_zero (i : Fin n) : slabDiff i 0 = 1 := by
  rw [slabDiff, diff, Test.sub_apply, translate_zero isEvenBump_chi (isEvenBump_narrow one_pos) le_rfl, splitProductTest_zero, sub_zero]

@[simp] theorem slabWave_zero (i : Fin n) : slabWave i 0 = 1 := by simp [slabWave, char, splitProductTest_zero]

@[simp] theorem integral_slabDiff (i : Fin n) : ∫ x, slabDiff i x = 0 := integral_sub_translate ..

@[simp] theorem integral_slabWave (i : Fin n) : ∫ x, slabWave i x = 0 := integral_realModulation level_product

theorem level_diff (i : Fin n) {F} : (diff i (product F)).level ∣ M :=
  (Test.level_sub_dvd (N := 1) (by simp) (Test.level_translate_dvd (by simp) (by simpa using integral_iff.1 (isVec_single i).int))).trans (one_dvd _)

theorem level_slabWave (j : Fin n) : (slabWave j).level ∣ 2 :=
  (Test.level_map_dvd ..).trans (Test.level_modulate_dvd ((Test.level_map_dvd ..).trans (by simp [splitProductTest])) (mem_lattice.2 fun i => by
    by_cases e : i = j
    · simpa [halfVec, e, -map_inv₀] using algebraMap_mem_multiples.2 ⟨1, by simp⟩
    · simp [halfVec, e]))

variable (n) in
theorem exists_split [NeZero n] : ∃ Y D : Test (Fin n) ℝ, Y.level ∣ 2 ∧ D.level ∣ 2 ∧ ∫ x, Y x = 0 ∧ D 0 = 0 ∧
    ∀ c g, Tri c g → Split c (c.G (up g • Y)) ((absDet (up g))⁻¹ * c.G (up g • D)) := by
  have p := test_integral_pos (n := n) cube_nonneg cube_zero
  refine ⟨slabDiff 0, (∫ x, cube n x)⁻¹ • (cube n - slabWave ⊤), level_diff _,
    (Test.level_smul_dvd ..).trans (Test.level_sub_dvd (by simp [cube, splitProductTest]) (level_slabWave _)), by simp, by simp, fun c g h => ?_⟩
  obtain ⟨s, B, A⟩ := h.bar ⊤
  have U := fun s φ => (c.carries_smul (up g)⁻¹).upto_eq s φ
  simp only [OrderIso.refl_apply, inv_inv] at U
  refine ⟨s, fun f l z => ?_, fun f l z => ?_, fun M z => scale_le (c := (up g)⁻¹ • c) (h.ball s) z⟩
  · obtain ⟨r, le, b, a⟩ : ∃ r ≤ s, Born ((up g)⁻¹ • c) 1 r ∧ HasIntegerLeadingCoords ((up g)⁻¹ • c) 0 r :=
      have ⟨r, b, a⟩ := h.bar 0
      (le_total r s).elim (⟨r, ·, b, a⟩) fun l => ⟨s, le_rfl, B.mono le_rfl, a.mono l le_rfl⟩
    have q := mul_le_mul_of_nonneg_left (h.slabDiff_le (i := 0) b) (z 0)
    have := upto_le (φ := f 0 • splitProductTest n 0 chi (narrow 1)) (ψ := up g⁻¹ • f) (h.ball r) (by simp [splitProductTest_zero]) fun x m => by
      by_cases e : splitProductTest n 0 chi (narrow 1) x = 0
      · rw [Test.smul_apply, e, smul_zero]; exact z _
      have ⟨i, e⟩ := a.integral_of_splitProductTest_ne_zero m isEvenBump_chi e
      have k {φ : Test (Fin n) ℝ} (l : φ.level ∣ 1) : φ x = φ 0 := (Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩).periodic
        (by ext j; exact (e j (by simp)).1) (by simpa using integral_iff.1 i)
      rw [Test.smul_apply, k (by simp [splitProductTest]), k (level_up l)]; simp [splitProductTest_zero]
    rw [map_smul, h.upto_productBump_eq_cubeUpto a, U, map_inv, smul_inv_smul] at this
    simp only [smul_G, inv_inv, slabDiff_zero, integral_slabDiff, Test.act_apply, Matrix.mulVec_zero, smul_eq_mul] at this q
    linarith [upto_mono (c := c) z le]
  obtain ⟨φ, e⟩ : ∃ φ, φ = up g⁻¹ • Test.mirror f := ⟨_, rfl⟩
  have i : ∫ x, φ x = (absDet (up g))⁻¹ * f 0 := by rw [e, Test.integral_act]; simp
  have m := Born.mean (φ := φ) (B.mono le_rfl (by simp; omega)) (e ▸ level_up (f.level_mirror_dvd.trans l)) (by simp [e, Matrix.mulVec_neg]) fun ξ => by
    rw [e, mirror_act_apply, Test.mirror_mirror]; exact mul_nonneg (absDet_pos _).le (div_nonneg (add_nonneg (z _) (z _)) two_pos.le)
  have := upto_le_G (c := (up g)⁻¹ • c) (s := s) (φ := (∫ x, cube n x) • φ - (∫ x, φ x) • cube n)
    (by rw [← Test.mass_apply, map_sub, map_smul, map_smul]; simp [mul_comm]) fun b => by
      rw [green_sub]; simpa [integral_const_mul] using m b
  have q := mul_le_mul_of_nonneg_left (h.le_slabWave A) (i ▸ mul_nonneg (inv_pos.2 (absDet_pos _)).le (z 0) : 0 ≤ ∫ x, φ x)
  have t := c.mirror.upto_add_mirror (-s) f
  have k := c.smul_G (up g)⁻¹
  simp only [mirror_mirror, neg_neg, mirror_G] at t
  simp only [map_sub, map_smul] at this
  simp only [smul_eq_mul, cubeUpto, U, k, inv_inv, cube_zero, slabWave_zero, integral_slabWave] at this q
  rw [show up g • φ = Test.mirror f by simp [e], ← t] at this
  rw [smul_comm, map_smul, smul_sub, map_sub, smul_eq_mul, ← mul_assoc, mul_comm (f 0), ← i, mul_left_comm, inv_mul_le_iff₀ p]
  linarith

structure IsTheta (M : ℕ) (θ : Test (Fin n) ℝ) : Prop where
  level : θ.level ∣ M
  nonneg (x : Fin n → 𝔸) : 0 ≤ θ x
  definite (x : Fin n → 𝔸) : 0 ≤ Test.mirror θ x

theorem IsTheta.mirror (h : IsTheta M φ) : IsTheta M (Test.mirror φ) :=
  ⟨φ.level_mirror_dvd.trans h.1, h.3, fun x => φ.mirror_mirror x ▸ div_nonneg (add_nonneg (h.2 _) (h.2 _)) two_pos.le⟩

theorem IsTheta.act (h : IsTheta M φ) (p : 0 ≤ y) (g : GL (Fin n) ℝ) : IsTheta M (y • up g • φ) :=
  ⟨(Test.level_smul_dvd ..).trans (level_up h.1), fun _ => mul_nonneg p (h.2 _), fun x => by
    rw [map_smul, Test.smul_apply, mirror_act_apply]; exact mul_nonneg p (mul_nonneg (absDet_pos _).le (h.3 _))⟩

variable (n) in
theorem exists_thetas (z : M ≠ 0) (l) : ∃ (k : ℕ) (θ : ℕ → Test (Fin n) ℝ), (∀ j, IsTheta M (θ j)) ∧ Summable (fun j => (θ j).sobolev l) ∧
    ∀ J x, 1 + ‖real x‖ < 2 ^ J → Test.envelope M k x ≤ ∑ j ∈ range J, θ j x := by
  have z' : (M : ℚ) ≠ 0 := mod_cast z
  obtain ⟨θ, t, big⟩ : ∃ θ : Test (Fin n) ℝ, IsTheta M θ ∧ ∀ x, ‖real x‖ ≤ 2 → finite x ∈ lattice (Fin n) (M : ℚ)⁻¹ → 1 ≤ θ x := by
    obtain ⟨F, e⟩ := (GraphBandOrders.isPair_gauss (d := n)).schwartz
    have p (x) : 0 ≤ Test.cell F 0 1 x := by rw [Test.cell_apply _ _ one_ne_zero, e]; split_ifs; exacts [(GraphBandOrders.gauss_pos _).le, le_rfl]
    have t : IsTheta M (shrink M (Test.cell F 0 1)) := by
      refine ⟨Test.level_dvd fun _ => ⟨z, fun {x} a => ?_, fun {x y} a b => ?_⟩, fun x => shrink_apply z' _ x ▸ p _, fun x => ?_⟩
      · rw [shrink_apply z'] at a; simpa [smul_mem_lattice_iff z'] using (Test.hasLevel _).support a
      · simp only [shrink_apply z']
        exact (Test.hasLevel _).periodic (by simp [a]) (by rw [← map_sub, ← smul_sub, map_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (by simpa using lattice_le_one b) M)
      · rw [mirror_shrink z', GraphBandOrders.IsPair.mirror (G := F) (e ▸ GraphBandOrders.isPair_gauss), shrink_apply (inv_ne_zero z')]; exact p _
    refine ⟨_, t.act (Real.exp_pos (Real.pi * (M * 2) ^ 2)).le 1, fun x a b => ?_⟩
    rw [map_one, one_smul, Test.smul_apply, shrink_apply z', Test.cell_of_mem _ one_ne_zero (by simpa [smul_mem_lattice_iff z']), e, GraphBandOrders.gauss, smul_eq_mul,
      ← Real.exp_add, Real.one_le_exp_iff, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul]
    simp; gcongr
  let d : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.scalar _ (.mk0 2 two_ne_zero)
  obtain ⟨C, zC, le⟩ := Test.sobolev_act_le (up d) l
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
  have s0 (φ : Test (Fin n) ℝ) : 0 ≤ φ.sobolev l := le_max_of_le_left (φ.gauge_nonneg l)
  refine ⟨k, fun j => ((2 ^ k) ^ j : ℝ)⁻¹ • up (d ^ j) • θ, fun j => t.act (by positivity) _, .of_nonneg_of_le (fun _ => s0 _) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 lt)).mul_right (θ.sobolev l)), fun J x lt => ?_⟩
  · rw [Test.sobolev, map_smul, Test.gauge_smul, Test.gauge_smul, ← mul_max_of_nonneg _ _ (norm_nonneg _), div_pow, div_eq_inv_mul, mul_assoc, Real.norm_of_nonneg (by positivity)]
    gcongr
    induction j with
    | zero => simp [Test.sobolev]
    | succ j ih => rw [pow_succ', map_mul, mul_smul, pow_succ', mul_assoc]; exact (le _).trans (mul_le_mul_of_nonneg_left ih zC.le)
  have p (j) := (t.act (y := ((2 ^ k) ^ j)⁻¹) (by positivity) (d ^ j)).2 x
  by_cases m : finite x ∉ lattice (Fin n) (M : ℚ)⁻¹
  · rw [Test.envelope, Set.indicator_of_notMem m, zero_mul]; exact sum_nonneg fun j _ => p j
  rw [not_not] at m
  obtain ⟨j, a, b⟩ := exists_nat_pow_near (x := 1 + ‖real x‖) (by simp) one_lt_two
  refine le_trans ?_ (single_le_sum (fun j _ => p j) (mem_range.2 ((pow_lt_pow_iff_right₀ one_lt_two).1 (a.trans_lt lt))))
  have e : (up (d ^ j))⁻¹.1.mulVec x = vec ((2 ^ j : ℝ)⁻¹ • real x) (finite x) := by
    rw [← map_inv, up_mulVec, ← map_pow, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    ext i <;> simp [Matrix.mulVec_diagonal]
  rw [Test.envelope, Set.indicator_of_mem m, Pi.one_apply, mul_comm, Test.smul_apply, Test.act_apply, e, smul_eq_mul, pow_right_comm]
  gcongr
  exact big _ (by rw [real_vec, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), ← pow_succ]; linarith) m

theorem Early.le {k B} {θ : ℕ → Test (Fin n) ℝ} (h : Early c s M y) (z : M ≠ 0) (t : ∀ j, IsTheta M (θ j))
    (big : ∀ J x, 1 + ‖real x‖ < 2 ^ J → Test.envelope M k x ≤ ∑ j ∈ range J, θ j x) (le : ∀ J, ∑ j ∈ range J, (c.upto s (θ j) - θ j 0 * y) ≤ B)
    (l : φ.level ∣ M) (zero : φ 0 = 0) {A} (zA : 0 ≤ A) (env : ∀ x, φ x ≤ A * Test.envelope M k x) : c.upto s φ ≤ A * B := by
  have e (R) : Test.cutoff R φ 0 = 0 := by simp [Test.cutoff_apply, zero]
  have : Tendsto (fun R => c.upto s (Test.cutoff R φ)) atTop (𝓝 (c.upto s φ)) := by
    simp only [c.upto_of_zero (e _), c.upto_of_zero zero]
    exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => (Test.continuous _).aestronglyMeasurable)
      (.of_forall fun R => .of_forall (Test.norm_cutoff_le R φ)) (c.fwd.integrable_early zero s).norm (.of_forall fun x => tendsto_nhds_of_eventually_eq <|
        ((eventually_gt_atTop 0).and (eventually_ge_atTop _)).mono fun R a => φ.cutoff_eq a.1 a.2)
  refine le_of_tendsto this ((eventually_gt_atTop 0).mono fun R p => ?_)
  obtain ⟨J, lt⟩ := pow_unbounded_of_one_lt (1 + R) one_lt_two
  have := h (A • ∑ j ∈ range J, θ j - Test.cutoff R φ)
    (Test.level_sub_dvd ((Test.level_smul_dvd ..).trans (Test.level_sum_dvd fun j _ => (t j).1)) ((φ.level_cutoff_dvd R).trans l))
  simp only [Test.sub_apply, Test.smul_apply, Test.sum_apply, smul_eq_mul, e, map_sub, map_smul, map_sum, sub_nonneg] at this
  have b (x) : Test.cutoff R φ x ≤ A * ∑ j ∈ range J, θ j x := by
    obtain e | e := le_or_gt (Test.cutoff R φ x) 0
    · exact e.trans (mul_nonneg zA (sum_nonneg fun j _ => (t j).2 x))
    grw [← big J x (by linarith [Test.of_cutoff p e.ne']), ← env]
    exact mul_le_of_le_one_left (pos_of_mul_pos_right e Test.schwartzBump_nonneg).le (le_of_abs_le Test.abs_bump_le_one)
  grw [← le J, sum_sub_distrib, ← sum_mul]
  linarith [this b]

structure Bounds (c : Chain n) (M k : ℕ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  le (φ : Exponent n) : φ.level ∣ M → ∀ A ≥ 0, (∀ x, φ.1 x ≤ A * Test.envelope M k x) → (∀ x, Test.mirror φ.1 x ≤ A * Test.envelope M k x) → c.G φ ≤ A * B

theorem sobolev_nonneg (φ : Test (Fin n) ℝ) (k) : 0 ≤ φ.sobolev k := le_max_of_le_left (φ.gauge_nonneg k)

theorem le_envelope {k A} (z : M ≠ 0) (l : φ.level ∣ M) (le : φ.gauge k ≤ A) (x) : |φ x| ≤ A * Test.envelope M k x :=
  ((Test.hasLevel_iff.2 ⟨z, l⟩).le_envelope k x).trans (mul_le_mul_of_nonneg_right ((φ.seminorm_le_gauge k).trans le) (Test.envelope_nonneg ..))

theorem Bounds.abs_le {k B} (h : Bounds c M k B) (z : M ≠ 0) (φ : Exponent n) (l : φ.level ∣ M) : |c.G φ| ≤ φ.1.sobolev k * B := by
  have a (x) := le_envelope z l (le_max_left .. : _ ≤ φ.1.sobolev k) x
  have b (x) := le_envelope z (φ.1.level_mirror_dvd.trans l) (le_max_right .. : _ ≤ φ.1.sobolev k) x
  simp only [abs_le'] at a b ⊢
  exact ⟨h.le φ l _ (sobolev_nonneg ..) (a · |>.1) (b · |>.1), by
    simpa using h.le (-φ) (by simpa [Exponent.level]) _ (sobolev_nonneg ..) (a · |>.2) (by simpa [Test.sobolev] using (b · |>.2))⟩

theorem Bounds.mono {k B B'} (h : Bounds c M k B) (l : B ≤ B') : Bounds c M k B' :=
  ⟨h.1.trans l, fun φ d A z a b => (h.le φ d A z a b).trans (mul_le_mul_of_nonneg_left l z)⟩

theorem eventually_small {α} {f : Filter α} {φ : α → Exponent n} {ε} (l : ∀ a, (φ a).level ∣ 2) (t : ∀ k, Tendsto (fun a => (φ a).1.seminorm k) f (𝓝 0)) (k)
    (z : 0 < ε) : ∀ᶠ a in f, ∀ {c : Chain n} {B}, Bounds c 2 k B → |c.G (φ a)| ≤ ε * B := by
  obtain ⟨j, C, zC, le⟩ := Test.sobolev_le (Fin n) k
  filter_upwards [(((t j).const_mul ((2 : ℕ) ^ j : ℝ)).const_mul C).eventually_le_const (u := ε) (by simpa)] with a s c B b
  have := b.1
  grw [b.abs_le two_ne_zero _ (l a), le, Test.gauge_le (l a) two_ne_zero le_rfl, s]

theorem eventually_up {ε} (l : φ.level ∣ 2) (i : ∫ x, φ x = 0) (k) (z : 0 < ε) :
    ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ∀ {c : Chain n} {B}, Bounds c 2 k B → |c.G (up g • φ) - c.G φ| ≤ ε * B := by
  simpa only [map_sub] using eventually_small (φ := fun g : GL (Fin n) ℝ => ⟨up g • φ - φ, by simp, by
    rw [← Test.mass_apply, map_sub]; simp [-Test.act_apply, Test.integral_act, i]⟩) (fun _ => Test.level_sub_dvd (level_up l) l) (tendsto_up φ) k z

variable {P : Type} [Divisors P]

structure HasUnits (c : P → Chain n) : Prop where
  unit (φ : Test (Fin n) ℝ) : (fun p => (c p).G φ) ∈ units P
  bound : ∃ k C, ∀ (φ : Test (Fin n) ℝ) p, |(c p).G φ| ≤ C * φ.gauge k * majorant p

namespace HasUnits
variable {c : P → Chain n} (h : HasUnits c)
include h

theorem flat {S} (φ) : FlatOn S fun p => (c p).G φ := .of_unit (h.unit φ)

theorem size : ∃ k, ∃ C ≥ 0, ∀ φ : Test (Fin n) ℝ, SizeLE (fun p => (c p).G φ) (C * φ.gauge k) := h.2.imp fun k ⟨C, b⟩ =>
  ⟨|C|, abs_nonneg _, fun φ p => (b φ p).trans (by have := φ.gauge_nonneg k; have := majorant_pos p; gcongr; exact le_abs_self _)⟩

theorem smul (g : GL (Fin n) 𝔸) : HasUnits fun p => g • c p := by
  refine ⟨fun φ => ?_, ?_⟩ <;> simp only [smul_G]
  · exact sub_mem (sub_mem (h.1 _) (Submodule.smul_mem _ (φ 0) (h.1 _))) (Submodule.smul_mem _ (∫ x, φ x) (h.1 _))
  obtain ⟨k, C, z, b⟩ := h.size
  obtain ⟨A, zA, a⟩ := Test.gauge_act_le (E := ℝ) g⁻¹ k
  obtain ⟨B, zB, i⟩ := Test.norm_integral_le (Fin n) ℝ
  obtain ⟨⟨X, x⟩, Y, y⟩ := And.intro (Exists.intro _ (b (g⁻¹ • origin n))) (Exists.intro _ (b (g⁻¹ • Test.mirror (origin n))))
  refine ⟨k + (Fintype.card (Fin n) + 1), C * A + X + B * Y, fun φ => (((b _).sub (x.mul_left _)).sub (y.mul_left _)).mono ?_⟩
  have := x.nonneg; have := y.nonneg
  grw [a, i, φ.norm_le_gauge k, φ.gauge_mono (k.le_add_right (Fintype.card (Fin n) + 1)), φ.gauge_mono ((Fintype.card (Fin n) + 1).le_add_left k)]
  exact le_of_eq (by ring)

theorem exists_series (z : M ≠ 0) : ∃ k Θ a b, FlatOn .univ Θ ∧ ∀ p y y', Split (c p) y y' → Bounds (c p) M k (Θ p - a * y - b * y') := by
  obtain ⟨l, C, zC, size⟩ := h.size
  obtain ⟨k, θ, t, sum, big⟩ := exists_thetas n z l
  have S (j) : SizeLE (fun p => (c p).G (θ j + Test.mirror (θ j))) (2 * C * (θ j).sobolev l) := by
    simp only [map_add]
    exact ((size _).add (size _)).mono (by rw [two_mul, add_mul]; gcongr; exacts [le_max_left .., le_max_right ..])
  obtain ⟨a, ha⟩ : Summable fun j => θ j 0 + Test.mirror (θ j) 0 := (sum.add sum).of_norm_bounded fun j =>
    norm_add_le_of_le (le_max_of_le_left (Test.norm_le_gauge ..)) (le_max_of_le_right (Test.norm_le_gauge ..))
  have F : FlatOn .univ fun p => ∑' j, (c p).G (θ j + Test.mirror (θ j)) := ⟨_, _, .tsum (fun j => .of_unit (h.1 _)) S (sum.mul_left _),
    .tsum (fun j => .of_unit (neg_mem (h.1 _))) (S · |>.neg) (sum.mul_left _), fun p _ => ⟨rfl, by simp only [Pi.neg_apply, tsum_neg, neg_neg]⟩⟩
  refine ⟨k, fun p => 2 * ((∑' j, (c p).G (θ j + Test.mirror (θ j))) + a * ((c p).anomaly M + (c p).mirror.anomaly M)), 2 * a, 2 * a,
    (F.add (((h.flat _).add (by simpa only [anomaly, mirror_G] using h.flat _)).const_mul a)).const_mul 2, fun p y y' ⟨s, E, L, le⟩ => ?_⟩
  have z' : (M : ℚ) ≠ 0 := mod_cast z
  replace E := E.level z (le M z)
  replace L := L.level z (by rw [Bars.scale_mirror _ z', neg_le_neg_iff, ← ((c p).fwd.scale M).le_iff_le, Bars.scale_inv _ z']; exact le M z)
  have sum := (SizeLE.summable S (sum.mul_left _) p).hasSum.sub (ha.mul_right (y - (c p).anomaly M + (y' - (c p).mirror.anomaly M)))
  have key (j) := And.intro (And.intro (E _ (t j).1 (t j).2) (L _ (t j).1 (t j).2)) <| And.intro (And.intro (E _ (t j).mirror.1 (t j).3) (L _ (t j).mirror.1 (t j).3)) <|
    And.intro ((c p).upto_add_mirror s (θ j)) ((c p).mirror.upto_add_mirror (-s) (θ j))
  simp only [mirror_mirror, neg_neg, mirror_G] at key
  have B (J) := sum_le_hasSum (range J) (fun j _ => by rw [map_add]; linarith [key j]) sum
  have B0 := B 0
  rw [sum_range_zero] at B0
  refine ⟨by linarith, fun φ l A zA u v => ?_⟩
  have x := E.le z t big (fun J => le_trans (sum_le_sum fun j _ => by rw [map_add]; linarith [key j]) (B J)) l φ.2 zA u
  have y := L.le z t big (fun J => le_trans (sum_le_sum fun j _ => by rw [map_add]; linarith [key j]) (B J)) (φ.1.level_mirror_dvd.trans l) (by simp) zA v
  linarith [(c p).upto_add_mirror s φ]

theorem exists_bound [NeZero n] : ∃ k U, FlatOn .univ U ∧ ∃ V ∈ 𝓝 (1 : GL (Fin n) ℝ), (∀ g ∈ V, ∀ p, Tri (c p) g → Bounds (c p) 2 k (U p)) ∧
    ∀ φ : Exponent n, ∃ W, FlatOn .univ W ∧ ∀ g ∈ V, ∀ p, Tri (c p) g → |(c p).G φ| ≤ W p := by
  obtain ⟨Y, D, lY, lD, iY, zD, split⟩ := exists_split n
  obtain ⟨k, Θ, a, b, F, le⟩ := h.exists_series two_ne_zero
  let D' (g : GL (Fin n) ℝ) : Exponent n := ⟨(absDet (up g))⁻¹ • up g • D - D, by simp [zD], by
    rw [← Test.mass_apply, map_sub, map_smul]; simp [-Test.act_apply, Test.integral_act, (absDet_pos _).ne']⟩
  have det : Tendsto (fun g : GL (Fin n) ℝ => (absDet (up g))⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using ((continuous_absDet.comp (continuous_up (n := n))).tendsto 1).inv₀ (by simp)
  have tD (k) : Tendsto (fun g => (D' g).1.seminorm k) (𝓝 1) (𝓝 0) := by
    have := (det.norm.mul (tendsto_up D k)).add ((det.sub_const 1).norm.mul_const (D.seminorm k))
    simp only [mul_zero, sub_self, norm_zero, zero_mul, add_zero, ← Test.seminorm_smul] at this
    exact squeeze_zero (fun _ => Test.seminorm_nonneg ..) (fun g => le_trans (le_of_eq (by congr 1; simp only [D']; generalize up g • D = E; module)) (Test.seminorm_add_le ..)) this
  obtain ⟨ε, zε, small⟩ := exists_pos_mul_lt one_pos (2 * (|a| + |b| + 1))
  let U (p) := Θ p - a * (c p).G Y - b * (c p).G D
  have FU : FlatOn .univ U := (F.sub ((h.flat _).const_mul _)).sub ((h.flat _).const_mul _)
  have : ∀ᶠ g in 𝓝 1, ∀ p, Tri (c p) g → Split (c p) ((c p).G Y - U p) ((c p).G D - U p) ∧ Bounds (c p) 2 k (2 * U p) := by
    filter_upwards [eventually_up lY iY k zε, eventually_small (φ := D') (fun _ => Test.level_sub_dvd ((Test.level_smul_dvd ..).trans (level_up lD)) lD) tD k zε] with g x y p t
    have B := le p _ _ (split _ g t)
    generalize e : Θ p - _ - _ = W at B
    replace x := x B
    replace y := y B
    simp only [D', map_sub, map_smul, smul_eq_mul] at y
    have s := mul_le_mul_of_nonneg_right small.le B.1
    have εW := mul_nonneg zε.le B.1
    have u := abs_le.1 ((abs_mul a _).trans_le (mul_le_mul_of_nonneg_left x (abs_nonneg a)))
    have v := abs_le.1 ((abs_mul b _).trans_le (mul_le_mul_of_nonneg_left y (abs_nonneg b)))
    rw [abs_le] at x y
    refine ⟨(split _ g t).mono ?_ ?_, B.mono ?_⟩ <;> simp only [U] <;> linarith
  refine ⟨k, _, FU.const_mul 2, _, this, fun g m p t => (m p t).2, fun φ => ?_⟩
  obtain ⟨l, Θ, a, b, F, le⟩ := h.exists_series φ.1.level_ne_zero
  exact ⟨_, ((F.sub (((h.flat Y).sub FU).const_mul a)).sub (((h.flat D).sub FU).const_mul b)).const_mul _,
    fun g m p t => (le p _ _ (m p t).1).abs_le φ.1.level_ne_zero φ dvd_rfl⟩

end HasUnits
end FormsAsCovers.Boundary.Lower
