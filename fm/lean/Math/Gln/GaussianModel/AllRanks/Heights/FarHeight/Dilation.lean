import Gln.GaussianModel.AllRanks.Heights.FarHeight.Scalar
import Gln.GaussianModel.AllRanks.Heights.FarHeight.LineHeights
import Gln.GaussianModel.AllRanks.Heights.NumberField

noncomputable section

namespace Grand
open GaussianFoundations Maass Filter Topology 𝔸 Far Scalar Real Finset MeasureTheory

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {ε Λ c : ℝ}

theorem Height.exists_sum_abs_addr_le (φ : Test (Fin n) ℝ) (p : 0 < ε) : ∃ χ : ContinuousProfile n, (∀ x, χ x ∈ Set.Icc 0 |φ x|) ∧
    ∀ X ≥ 1, ∀ T : Finset _, ∑ t ∈ T, |φ (addr X t)| ≤ ∑ t ∈ T, χ (addr X t) + ε * X ^ n := by
  have z := φ.level_ne_zero
  obtain ⟨A, -, le⟩ := sum_slow_le n
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt p (A * φ.level ^ n)
  have w : Continuous (weight (n := n)) := .rpow_const (by fun_prop) fun _ => .inl (by positivity)
  have w0 x := mul_pos pos (weight_pos (n := n) x)
  refine ⟨⟨⟨fun x => max (|φ x| - δ * weight x) 0, by fun_prop⟩, .of_support_subset_isCompact (isCompact_univ_pi fun _ =>
    (isCompact_closedBall (0 : ℝ) (φ.seminorm (n + 1 + 1) / δ)).prod (isCompact_multiples (q := (φ.level : ℚ)⁻¹))) fun x h i _ => ?_⟩,
    fun x => by simp [(w0 x).le], fun X x T => ?_⟩
  · replace h : δ * weight x < ‖φ x‖ := by simpa using h
    refine ⟨mem_closedBall_zero_iff.2 ((PiLp.norm_apply_le (real x) i).trans ((le_div_iff₀ pos).2 ?_)),
      mem_lattice.1 (lives dvd_rfl z x (norm_pos_iff.1 ((w0 x).trans h))) i⟩
    grw [← φ.le_seminorm _ x, ← h, pow_succ]
    linarith [mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (weight_pos x)).1 (inv_weight_le x)) (show 0 ≤ δ * (1 + ‖real x‖) by positivity)]
  have bound : ∑ t ∈ T, major φ.level (addr X t) ≤ A * (φ.level * X) ^ n := by
    simpa using le 1 _ X 1 z x (by simp) (fun R r _ _ => by simpa using one_le_rpow r (by simp)) T
  grw [← small, show A * φ.level ^ n * δ * X ^ n = δ * (A * (φ.level * X) ^ n) by ring, ← bound, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  change _ ≤ max _ 0 + _
  unfold major; split_ifs with m
  · exact sub_le_iff_le_add.1 (le_max_left ..)
  · simp [not_imp_comm.1 (lives dvd_rfl z _) m]

theorem InvertibleMatrixClass.tilt_eq_of_size {X Y : InvertibleMatrixClass L} (h : (X / Y).Size 0 0) (l : 0 ≤ Λ) : X.tilt Λ = Y.tilt Λ := by
  have key {X Y : InvertibleMatrixClass L} (h : (X / Y).Size 0 0) : X.tilt Λ ≤ Y.tilt Λ := by
    obtain ⟨s, δ, y, e⟩ := Y.exists_tilt l
    linarith [div_one X ▸ (h.trans ((div_one Y).symm ▸ y)).tilt_le l]
  exact (key h).antisymm (key (by simpa using h.inv))

namespace FarHeight
variable (H : FarHeight W n) {φ ψ : Test (Fin n) ℝ}

theorem eventually_sum_abs_le (φ : Test (Fin n) ℝ) (l : ∫ x, |φ x| < c) : ∀ᶠ k in H.𝒰, ∀ T : Finset _, ∑ t ∈ T, |φ (addr (H.side k) t)| ≤ c * H.side k ^ n := by
  obtain ⟨d, a, b⟩ := exists_between l
  obtain ⟨χ, m, le⟩ := Height.exists_sum_abs_addr_le φ (sub_pos.2 b)
  filter_upwards [((tendsto_degree χ).comp ((tendsto_lattice W).comp H.tendsto)).eventually_le_const <| lt_of_le_of_lt
    (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) φ.integrable.abs (.of_forall fun x => max_le (m x).2 (abs_nonneg _))) a] with k h T
  simp only [Function.comp, Far.degree, max_eq_left (m _).1, address_eq, density_eq, div_le_iff₀ (pow_pos (H.side_pos k) n)] at h
  grw [le _ (H.dir k).one_le, sub_mul, ← h, ← sum_filter_ne_zero T,
    sum_le_sum_of_subset_of_nonneg (t := vectors (H.pt k).g χ) (fun t => by simp [address_eq]) fun _ _ _ => (m _).1]
  simp

open Classical in
theorem tendsto_sum_zero (φ : Test (Fin n) ℝ) (T : ℕ → Finset (Fin n → ℚ)) :
    Tendsto (fun k => (∑ t ∈ T k with (H.dir k).site t = 0, φ (addr (H.side k) t)) / H.side k ^ n - (if 0 ∈ T k then φ 0 else 0) / H.side k ^ n) H.𝒰 (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨χ, -, le⟩ := Height.exists_sum_abs_addr_le φ p
  filter_upwards [H.tendsto.eventually (eventually_injOn W (χ.hasCompactSupport.insert 0))] with k inj
  have pos := pow_pos (H.side_pos k) n
  have e : ∑ t ∈ T k with (H.dir k).site t = 0, φ (addr (H.side k) t) - (if 0 ∈ T k then φ 0 else 0) =
      ∑ t ∈ {t ∈ T k | (H.dir k).site t = 0}.erase 0, φ (addr (H.side k) t) := by split <;> simp [*]
  grw [mem_closedBall_zero_iff, ← sub_div, e, norm_div, norm_of_nonneg pos.le, div_le_iff₀ pos, norm_eq_abs, abs_sum_le_sum_abs, le _ (H.dir k).one_le, sum_eq_zero, zero_add]
  exact fun t m => by_contra fun z => ne_of_mem_erase m (inj (.inr (subset_tsupport _ (by rwa [← address_eq] at z))) (by simp) (by simp_all [site_eq]))

variable [NeZero n]

theorem size_dilate {q : ℚ} (z : q ≠ 0) (e : ∀ x, ψ x = φ (q • x)) :
    (H.IsNumber (fun k => powSeq τ q ((∫ x, φ x) * H.side k ^ n)) fun k => ((∫ x, φ x) * H.side k ^ n) • Weil.logs (q : H.K k)) ∧
      (H.rho 0 (φ - ψ) / matrixClass (H.number fun k => powSeq τ q ((∫ x, φ x) * H.side k ^ n))).Size 0 0 := by
  classical
  have deg k (a : ℝ) : Weil.deg |(a * H.side k ^ n) • Weil.logs (q : H.K k)| ≤ |a| * (2 * log q.num.natAbs + 2 * log q.den) * H.unit k := by
    have := H.side_pos k
    have e : Weil.logs (q : H.K k) = Weil.logs (q.num.natAbs : H.K k) + -Weil.logs (q.den : H.K k) := by
      rw [Rat.cast_def, div_eq_mul_inv, Weil.logs_mul (by simpa) (by simp), Weil.logs_inv, Nat.cast_natAbs]
      rcases abs_choice q.num with h | h <;> simp [h]
    grw [Weil.deg_abs_smul, e, Weil.deg_abs_add, abs_neg, deg_logs_nat, deg_logs_nat, abs_mul, abs_of_pos (pow_pos this n), H.le_unit, mul_right_comm]
  have num : H.IsNumber _ _ := ⟨fun k => hasLogs_powSeq (H.e k) q ((∫ x, φ x) * H.side k ^ n), _, .of_forall fun k => deg k _⟩
  let T k := H.window k ∪ (H.window k).image (q • ·)
  have v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ := (H.eventually_covers φ).mono fun k h t a b => mem_union_left _ (h t a b)
  have v' : ∀ᶠ k in H.𝒰, Covers (H.side k) ((T k).image (q⁻¹ • ·)) ψ := (H.eventually_covers ψ).mono fun k h t a b =>
    mem_image.2 ⟨_, mem_union_right _ (mem_image_of_mem _ (h t a b)), inv_smul_smul₀ z t⟩
  have x := H.origin.isNumber φ v fun _ => hasLogs_powers ..
  have y := H.origin.isNumber ψ v' fun _ => hasLogs_powers ..
  have a := ((H.origin.size_number_div φ v x.logs).div (H.origin.size_number_div ψ v' y.logs)).inv
  rw [div_div_div_comm, inv_div, ← H.origin.rho_sub, div_eq_mul_inv (matrixClass _), ← matrixClass_inv, ← matrixClass_mul_of_scalar x.on_number, ← div_eq_mul_inv, ← x.number_div y] at a
  refine ⟨num, (a.trans ((x.div y).size_div num (s := 0) fun ε p => ?_)).mono (by simp) (by simp)⟩
  have zero := (tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side |>.const_div_atTop
  have t := ((((tendsto_sum φ H.tendsto_side v).sub (H.tendsto_sum_zero φ T)).sub ((zero (φ 0)).if' (p := (0 ∈ T ·)) (zero 0))).sub_const (∫ x, φ x)).abs.mul_const
    (2 * log q.num.natAbs + 2 * log q.den)
  filter_upwards [t.eventually_le_const (u := 0 + ε) (by simpa)] with k l
  refine le_trans (le_of_eq ?_) ((deg k _).trans (mul_le_mul_of_nonneg_right l (H.unit_pos k).le))
  have := H.side_pos k
  congr 2
  simp only [Function.comp, ← ite_div, sub_mul, div_mul_cancel₀ _ (pow_pos this n).ne', sub_sub_sub_cancel_right, sub_smul, sub_left_inj]
  rw [SmallDir.scalar, SmallDir.scalar, sum_image (smul_right_injective _ (inv_ne_zero z)).injOn, sub_sub, sub_add_cancel, sum_filter, sum_smul, sum_smul, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp [Rat.smul_def, Weil.logs_mul, *]

theorem tendsto_tilt_dilate {q : ℤ} (z : q ≠ 0) (e : ∀ x, ψ x = φ ((q : ℚ) • x)) (l : 0 ≤ Λ) :
    Tendsto (fun k => min Λ (|∫ x, φ x| * log q / H.excess k)) H.𝒰 (𝓝 ((H.rho 0 (φ - ψ)).tilt Λ)) := by
  obtain ⟨num, h⟩ := H.size_dilate (by simpa) e
  rw [InvertibleMatrixClass.tilt_eq_of_size h l, InvertibleMatrixClass.tilt_matrixClass]
  refine (ModelUltralimit.tendsto_tiltHt num.to_number l).congr fun k => ?_
  have := H.side_pos k; have := H.excess_pos k; have u := H.unit_pos k
  rw [← numPow, tiltHt_numPow _ _ _ (by positivity), ← min_div_div_right u.le, abs_mul, abs_of_pos (a := _ ^ n) (by positivity), unit]
  congr 1 <;> field

theorem tilt_dilate {q : ℤ} (z : q ≠ 0) (e : ∀ x, ψ x = φ ((q : ℚ) • x)) (t : ∀ k, H.excess k = c) (l : 0 ≤ Λ) :
    (H.rho 0 (φ - ψ)).tilt Λ = min Λ (|∫ x, φ x| * log q / c) := tendsto_nhds_unique (H.tendsto_tilt_dilate z e l) (by simp [t])

theorem tilt_dilate_line {q : ℤ} (z : q ≠ 0) (e : ∀ x, ψ x = φ ((q : ℚ) • x)) (t : Tendsto H.excess H.𝒰 atTop) (l : 0 ≤ Λ) : (H.rho 0 (φ - ψ)).tilt Λ = 0 :=
  (tendsto_nhds_unique (H.tendsto_tilt_dilate z e l) (tendsto_const_nhds.min (t.const_div_atTop _))).trans (min_eq_right l)

theorem rhoHt_dilate {q : ℤ} (z : q ≠ 0) (e : ∀ x, ψ x = φ ((q : ℚ) • x)) (h : ∫ x, φ x = 0) : H.rhoHt 0 (ψ - φ) = 0 := by
  rw [← neg_sub, H.origin.rhoHt_neg]
  exact (H.origin.rhoHt_nonneg _).antisymm' <| (H.origin.rhoHt_le_iff _).2 <| InvertibleMatrixClass.size_iff_tilt.2 fun Λ l =>
    le_of_tendsto' (H.tendsto_tilt_dilate z e l) (by simp [h])

end FarHeight

theorem IntPoint.size_rho (x : IntPoint W n) (big : ∀ k, x.side k ≤ exp (x.excess k)) (φ : Test (Fin n) ℝ) : (x.far.rho 0 φ).Size (5 * ∫ u, |φ u|) 0 := by
  classical
  have v : ∀ᶠ k in x.far.𝒰, Covers (x.far.side k) {t ∈ x.far.window k | ‖t‖ ≤ x.side k ^ 2 ∧ φ (addr (x.side k) t) ≠ 0} φ :=
    (x.far.eventually_covers φ).mono fun k h t a b => mem_filter.2 ⟨h t a b, a, b⟩
  have y := x.far.origin.isNumber φ v fun _ => hasLogs_powers ..
  have near := (x.far.origin.size_number_div φ v y.logs).inv
  rw [inv_div] at near
  refine div_one (x.far.rho 0 φ) ▸ (near.trans (t := 5 * ∫ u, |φ u|) (ε := 0) ?_).mono (by simp) (by simp)
  rw [div_one]
  refine y.size fun ε p => ?_
  filter_upwards [x.far.eventually_sum_abs_le φ (lt_add_of_pos_right _ (show 0 < ε / 5 by positivity)),
    x.tendsto_excess.eventually_ge_atTop (4 * log φ.level)] with k sum l
  have z := φ.level_ne_zero; have T := x.one_le_excess k; have X : 0 < x.side k := x.far.side_pos k
  replace sum := mul_le_mul_of_nonneg_right (sum {t ∈ x.far.window k | ‖t‖ ≤ x.side k ^ 2 ∧ φ (addr (x.side k) t) ≠ 0}) (show 0 ≤ 5 * x.excess k by positivity)
  refine (Weil.deg_mono (Weil.abs_sum_le _ _ _)).trans (le_trans ?_ (sum.trans_eq (by simp [FarHeight.unit]; ring)))
  rw [map_sum, sum_mul]; refine sum_le_sum fun t m => ?_
  obtain ⟨-, near, m⟩ := mem_filter.1 m
  obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 (finite_addr _ t ▸ lives dvd_rfl z _ m)
  rw [map_smul, smul_eq_mul]; gcongr
  let S : SmallDir n _ _ (Fld n) := .ofIntegral (x.α k) (x.integral k) T (x.one_le_side k) (x.le_exp k)
  have e : (φ.level : ℤ) • S.site (frac φ.level u) = S.site fun i => u i := by rw [← map_zsmul]; congr 1; ext; simp [frac_apply]; field
  have h := S.house_le fun i => u i
  rw [Scalar.norm_intCast] at h
  rw [norm_frac, div_le_iff₀ (by positivity)] at near
  grw [near, show x.side k ^ 2 * φ.level / x.side k = x.side k * φ.level by field, big, le_exp_log (φ.level : ℝ), ← exp_add, ← exp_add] at h
  replace h := FarCycle.height_le_of_house_le ((SmallDir.mem_ofIntegral ..).1 (S.site_mem u)) (by positivity) h
  change Weil.deg |Weil.logs (0 + S.site _)| ≤ _
  grw [zero_add, FarCycle.deg_abs_logs, FarCycle.height_le_log_add_height_smul (N := φ.level) (by simpa), e, h, Int.cast_natCast]; linarith

end Grand
