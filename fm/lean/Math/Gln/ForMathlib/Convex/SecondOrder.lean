import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Topology Set intervalIntegral

theorem ConvexOn.exists_sub_quadratic_isLittleO_sq {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    ∃ s l κ : ℝ, (fun x => f (s + x) - (f s + l * x + κ * x ^ 2)) =o[𝓝 0] (· ^ 2) := by
  let g (x : ℝ) := derivWithin f (Ioi x) x
  have mono : Monotone g := by simpa using hf.monotoneOn_rightDeriv
  obtain ⟨s, c, slope⟩ : ∃ s c, HasDerivAt g c s :=
    mono.ae_differentiableAt.exists.imp fun _ h => ⟨_, h.hasDerivAt⟩
  refine ⟨s, g s, c / 2, .of_bound fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := Metric.eventually_nhds_iff.1 (slope.isLittleO.def hε)
  filter_upwards [eventually_abs_sub_lt 0 hδ] with x near
  have increment : ∫ y in s..s + x, g y = f (s + x) - f s :=
    integral_eq_sub_of_hasDeriv_right hf.locallyLipschitz.continuous.continuousOn
      (fun y _ => hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)) mono.intervalIntegrable
  calc _ = ‖∫ y in s..s + x, g y - g s - (y - s) • c‖ := by
        rw [integral_sub (mono.intervalIntegrable.sub (by simp)) (by simp),
          integral_sub mono.intervalIntegrable (by simp), increment]
        congr 1
        simp
        ring
    _ ≤ ε * |x| * |s + x - s| := norm_integral_le_of_norm_le_const fun y hy => by
        have nearer : |y - s| ≤ |x| := by grind [mem_uIoc]
        grw [small (nearer.trans_lt (by simpa using near)), ← nearer, Real.norm_eq_abs]
    _ = _ := by simp [sq, mul_assoc]

theorem Seminorm.exists_frame_isLittleO_sq (ν : Seminorm ℝ (ℝ × ℝ)) (pos : ∀ p ≠ 0, 0 < ν p) :
    ∃ (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (κ : ℝ), (∀ p ≠ 0, A p ≠ 0) ∧
      (fun x => ν (A (x, 1)) - 1 - κ * x ^ 2) =o[𝓝 0] (· ^ 2) := by
  have convex : ConvexOn ℝ .univ fun x => ν (x, 1) :=
    (ν.convexOn.comp_affineMap (.lineMap (0, 1) (1, 1))).congr fun _ _ =>
      by simp [AffineMap.lineMap_apply]
  obtain ⟨s, l, κ, expansion⟩ := convex.exists_sub_quadratic_isLittleO_sq
  obtain ⟨ρ, remainder, eq⟩ := expansion.exists_eq_mul
  set m := ν (s, 1)
  have hm : 0 < m := pos _ (by simp)
  let A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    .coprod (.toSpanSingleton _ _ (m - l * s, -l)) (.toSpanSingleton _ _ (m⁻¹ • (s, 1)))
  have injective (p) (ne : p ≠ 0) : A p ≠ 0 := fun zero => by
    obtain ⟨first, second⟩ : p.1 * (m - l * s) + p.2 / m * s = 0 ∧ p.1 * -l + p.2 / m = 0 := by
      simpa [A, Prod.ext_iff, div_eq_mul_inv, mul_assoc] using zero
    have height : p.1 * m = 0 := by linear_combination first - s * second
    simp_all [Prod.ext_iff, hm.ne']
  let t (x : ℝ) := (1 - l * (m * x)) / m
  let u (x : ℝ) := m * x / t x
  have t_lim : Tendsto t (𝓝 0) (𝓝 m⁻¹) := Continuous.tendsto' (by fun_prop) _ _ (by simp [t])
  have u_lim : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa using! ((tendsto_id (x := 𝓝 0)).const_mul m).div t_lim (by positivity)
  let K (x : ℝ) := (κ + ρ (u x)) * m ^ 2 / t x
  have value : ∀ᶠ x in 𝓝 0, ν (A (x, 1)) = 1 + K x * x ^ 2 := by
    filter_upwards [u_lim.eventually eq, t_lim.eventually_const_lt (inv_pos.2 hm)]
      with x (at_u : ν (s + u x, 1) - (m + l * u x + κ * u x ^ 2) = ρ (u x) * u x ^ 2) t_pos
    have shift : t x * u x = m * x := mul_div_cancel₀ _ t_pos.ne'
    have height : m * t x + l * (m * x) = 1 := by simp [t, mul_div_cancel₀, hm.ne']
    calc ν (A (x, 1))
      _ = ν (t x • (s + u x, 1)) := by
          congr 1
          ext <;> simp [A, mul_add, shift] <;> simp only [t] <;> field
      _ = t x * ν (s + u x, 1) := by rw [map_smul_eq_mul, Real.norm_of_nonneg t_pos.le]
      _ = 1 + (κ + ρ (u x)) * (t x * u x ^ 2) := by
          linear_combination t x * at_u + l * shift + height
      _ = 1 + K x * x ^ 2 := by
          simp only [K, u]
          field
  have K_lim : Tendsto K (𝓝 0) (𝓝 (κ * m ^ 3)) := by
    have ρ_lim : Tendsto (fun x => ρ (u x)) (𝓝 0) (𝓝 0) := remainder.comp u_lim
    rw [show κ * m ^ 3 = (κ + 0) * m ^ 2 / m⁻¹ by field]
    exact ((ρ_lim.const_add κ).mul_const _).div t_lim (by positivity)
  refine ⟨A, κ * m ^ 3, injective, Asymptotics.isLittleO_iff_exists_eq_mul.2
    ⟨fun x => K x - κ * m ^ 3, tendsto_sub_nhds_zero_iff.2 K_lim, ?_⟩⟩
  filter_upwards [value] with x hx
  simp [hx, sub_mul]

open MeasureTheory in
theorem Seminorm.exists_nearly_straight_paths (ν : Seminorm ℝ (ℝ × ℝ)) (v : ℝ × ℝ)
    {X : Set (ℝ × ℝ)} (hX : X.Finite) {η : ℝ} (pos : 0 < η) :
    ∃ e e', ∀ x ∈ X, ν (x - e) + ν v + ν (e' - (x + v)) ≤ ν (e' - e) + η := by
  have continuous : Continuous ν := ν.convexOn.locallyLipschitz.continuous
  obtain ⟨C, -, bound⟩ := ν.bound_of_continuous_normedSpace continuous
  have lipschitz := LipschitzWith.of_le_add_mul' (f := ν) C fun p q => by
    grw [dist_eq_norm, ← bound, ← map_add_le_add, add_sub_cancel]
  have isOpen : IsOpen {u | ν (u - v) < η / 3} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨u, smooth, near : ν (u - v) < η / 3⟩ :=
    (volume.dense_of_ae lipschitz.ae_differentiableAt).exists_mem_open isOpen ⟨v, by simpa⟩
  have slope (x) : Tendsto (fun M : ℝ => ν (M • u + x) - M * ν u) atTop (𝓝 (fderiv ℝ ν u x)) := by
    refine (smooth.hasFDerivAt.lim x tendsto_norm_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M pos
    simpa [mul_sub, pos.ne', abs_of_pos pos] using (map_smul_eq_mul ν M (u + M⁻¹ • x)).symm
  have between (x) (_ : x ∈ X) :
      ∀ᶠ M in atTop, ν (M • u + x) - M * ν u + (ν (M • u + -x) - M * ν u) < η / 3 :=
    ((slope x).add (slope (-x))).eventually_lt_const (by simpa)
  obtain ⟨M, far, large⟩ := ((hX.eventually_all.2 between).and (eventually_ge_atTop 0)).exists
  refine ⟨-(M • u), (M + 1) • u, fun x hx => ?_⟩
  calc _ ≤ ν (M • u + x) + (ν u + ν (u - v)) + (ν (M • u + -x) + ν (u - v)) := by
        gcongr
        · simp [add_comm]
        · simpa [map_sub_rev ν v] using map_add_le_add ν u (v - u)
        · convert map_add_le_add ν (M • u + -x) (u - v) using 2
          module
    _ ≤ (M + 1 + M) * ν u + η := by linarith [far x hx]
    _ = _ := by rw [sub_neg_eq_add, ← add_smul, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
