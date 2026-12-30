import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.WalkStep

open Complex Matrix MeasureTheory
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ} {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem walk_reach_zero (W : Submodule ℝ (Ten ℝ J (g + g))) (r : ℝ) (k : Mat ℝ (g + g)) :
    Reach W r 0 k k :=
  ⟨fun _ => k, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem walk_reach_mono {W : Submodule ℝ (Ten ℝ J (g + g))} {r r' : ℝ} {m : ℕ}
    {k k' : Mat ℝ (g + g)} (h : Reach W r' m k k') (hr : r' ≤ r) : Reach W r m k k' := by
  obtain ⟨c, h0, hm, hs⟩ := h
  refine ⟨c, h0, hm, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, T, hT, h4, h5⟩ := hs i hi
  exact ⟨h1, h2, h3.trans hr, T, hT, h4.trans hr, h5⟩

theorem log_normSq_add_le_of_polynomial_growth (hg : 0 < g) {Φ : Mat ℂ (g + g) → ℂ} {A : ℝ} {a : ℕ}
    (hA : ∀ s, IsSymplecticMatrix s → ‖Φ (cx s)‖ ≤ A * nm s ^ a) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) {Z : ℝ} (hZ : nm s ≤ Z) :
    Real.log (‖Φ (cx s)‖ ^ 2 + η) ≤ Real.log (A ^ 2 + 1) + 2 * a * Real.log Z := by
  have h1 : 1 ≤ nm s := hs.one_le_matrixNorm_of_isSymplectic hg
  have hZ1 : 1 ≤ Z := h1.trans hZ
  have hP := hA s hs
  have hsq : ‖Φ (cx s)‖ ^ 2 ≤ (A * nm s ^ a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
  have hmono : (A * nm s ^ a) ^ 2 ≤ A ^ 2 * Z ^ (a * 2) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hZ _) (sq_nonneg A)
  have hZp : 1 ≤ Z ^ (a * 2) := one_le_pow₀ hZ1
  have hle : ‖Φ (cx s)‖ ^ 2 + η ≤ (A ^ 2 + 1) * Z ^ (a * 2) := by nlinarith [sq_nonneg A]
  have hZ0 : 0 < Z ^ (a * 2) := pow_pos (by linarith) _
  calc Real.log (‖Φ (cx s)‖ ^ 2 + η) ≤ Real.log ((A ^ 2 + 1) * Z ^ (a * 2)) :=
        Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) hη) hle
    _ = Real.log (A ^ 2 + 1) + 2 * a * Real.log Z := by
        rw [Real.log_mul (by positivity) hZ0.ne', Real.log_pow]
        push_cast
        ring

theorem entrySumNorm_basisExp_le (b : Fin d → Mat ℝ n) {δ : ℝ} (hδ : δ * ∑ i, nm (b i) ≤ 1)
    {y : Fin d → ℝ} (hy : ‖y‖ ≤ δ) : nm (eb b y) ≤ 2 + nm (1 : Mat ℝ n) := by
  have hsum : nm (∑ i, y i • b i) ≤ ∑ i, nm (y i • b i) :=
    Finset.le_sum_of_subadditive (nm : Mat ℝ n → ℝ)
      (eq_zero_of_nm_eq_zero.2 rfl : nm (0 : Mat ℝ n) = 0).le (fun x y => nm_add x y) _ _
  have hterm : ∀ i, nm (y i • b i) ≤ δ * nm (b i) := fun i =>
    (nm_smul _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_le_pi_norm y i).trans hy) (matrixNorm_nonneg₅ _))
  have hY : nm (∑ i, y i • b i) ≤ 1 := by
    refine hsum.trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [← Finset.mul_sum]
    exact hδ
  have h1 := entryNorm_exp_sub_one_le hY
  have h2 := nm_add (NormedSpace.exp (∑ i, y i • b i) - 1) 1
  rw [sub_add_cancel] at h2
  unfold eb
  linarith

theorem log_normSq_basisExp_le (hg : 0 < g) {Φ : Mat ℂ (g + g) → ℂ} {A : ℝ} {a : ℕ}
    (hA : ∀ s, IsSymplecticMatrix s → ‖Φ (cx s)‖ ≤ A * nm s ^ a) {W : Submodule ℝ (Ten ℝ J (g + g))}
    {b : Fin d → Mat ℝ (g + g)} (hW : (lin b : Set _) = stabL W) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) {δ : ℝ} (hδS : δ * ∑ i, nm (b i) ≤ 1) {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k)
    {i : ℕ} {N : ℝ} (hN : 1 ≤ N) (hnk : nm k ≤ 2 ^ i * N) {y : Fin d → ℝ} (hy : ‖y‖ ≤ δ) :
    Real.log (‖Φ (cx (k * eb b y))‖ ^ 2 + η) ≤ Real.log (A ^ 2 + 1) +
      2 * a * (Real.log N + Real.log (2 + nm (1 : Mat ℝ (g + g)))) + 2 * a * Real.log 2 * i := by
  have hB : 1 ≤ 2 + nm (1 : Mat ℝ (g + g)) := by have := matrixNorm_nonneg₅ (1 : Mat ℝ (g + g)); linarith
  have hZ : nm (k * eb b y) ≤ 2 ^ i * N * (2 + nm (1 : Mat ℝ (g + g))) :=
    (matrixNorm_mul_le₄ _ _).trans (mul_le_mul hnk (entrySumNorm_basisExp_le b hδS hy) (matrixNorm_nonneg₅ _)
      (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)))
  have h := log_normSq_add_le_of_polynomial_growth hg hA hη hη1 (hk.mul (symplectic_basisExp hW y)) hZ
  have hl : Real.log (2 ^ i * N * (2 + nm (1 : Mat ℝ (g + g))))
      = i * Real.log 2 + Real.log N + Real.log (2 + nm (1 : Mat ℝ (g + g))) := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith),
      Real.log_pow]
  rw [hl] at h
  linarith

theorem exists_half_norm_le_norm_basisExp {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hW : (lin b : Set _) = stabL W) {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ)
    {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) (h₀ : Φ (cx k) ≠ 0) :
    ∃ δ₁ > (0 : ℝ), ∀ y : Fin d → ℝ, ‖y‖ ≤ δ₁ → ‖Φ (cx k)‖ / 2 ≤ ‖Φ (cx (k * eb b y))‖ := by
  have hc : Continuous fun y : Fin d → ℝ => ‖Φ (cx (k * eb b y))‖ :=
    (continuous_comp_of_holomorphic hΦ (continuous_complexify_matrix.comp (continuous_const.mul (continuous_basisExp b)))
      fun y => complexify_mem_domain_of_symplectic (hk.mul (symplectic_basisExp hW y))).norm
  have he : eb b 0 = 1 := by simp [eb]
  have hp : 0 < ‖Φ (cx k)‖ := norm_pos_iff.2 h₀
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc.continuousAt (‖Φ (cx k)‖ / 2)
    (by linarith)
  refine ⟨δ / 2, by linarith, fun y hy => ?_⟩
  have h := hball (show dist y 0 < δ by rw [dist_zero_right]; linarith)
  rw [he, mul_one, Real.dist_eq] at h
  have := (abs_lt.1 h).1
  linarith

theorem integral_closedBall_le_mul_volume {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {δ M : ℝ}
    (h : ∀ y, ‖y‖ ≤ δ → f y ≤ M) :
    ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, f y
      ≤ M * volume.real (Metric.closedBall (0 : Fin d → ℝ) δ) := by
  have hQc := isCompact_closedBall (0 : Fin d → ℝ) δ
  calc ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, f y
      ≤ ∫ _ in Metric.closedBall (0 : Fin d → ℝ) δ, M :=
        setIntegral_mono_on (hf.continuousOn.integrableOn_compact hQc)
          (continuous_const.continuousOn.integrableOn_compact hQc) measurableSet_closedBall
          fun y hy => h y (mem_closedBall_zero_iff.1 hy)
    _ = M * volume.real (Metric.closedBall (0 : Fin d → ℝ) δ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

theorem mul_volume_le_integral_closedBall {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {δ M : ℝ}
    (h : ∀ y, ‖y‖ ≤ δ → M ≤ f y) :
    M * volume.real (Metric.closedBall (0 : Fin d → ℝ) δ)
      ≤ ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, f y := by
  have hQc := isCompact_closedBall (0 : Fin d → ℝ) δ
  calc M * volume.real (Metric.closedBall (0 : Fin d → ℝ) δ)
      = ∫ _ in Metric.closedBall (0 : Fin d → ℝ) δ, M := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, f y :=
        setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact hQc)
          (hf.continuousOn.integrableOn_compact hQc) measurableSet_closedBall
          fun y hy => h y (mem_closedBall_zero_iff.1 hy)

theorem volume_real_pi_closedBall {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (Metric.closedBall (0 : Fin d → ℝ) δ) = (2 * δ) ^ d := by
  rw [measureReal_def, Real.volume_pi_closedBall _ hδ,
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) _), Fintype.card_fin]

theorem markov_half_volume_closedBall_le {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {δ U L : ℝ} (hUL : 0 < U + L)
    (hU : ∀ y, ‖y‖ ≤ δ → f y ≤ U)
    (hL : -L * volume.real (Metric.closedBall (0 : Fin d → ℝ) δ)
      ≤ ∫ y in Metric.closedBall (0 : Fin d → ℝ) δ, f y) :
    volume.real (Metric.closedBall (0 : Fin d → ℝ) δ) / 2
      ≤ volume.real {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ -(2 * L + U) < f y} := by
  set Q := Metric.closedBall (0 : Fin d → ℝ) δ with hQ
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hQf : volume Q ≠ ⊤ := hQc.measure_lt_top.ne
  have hint : IntegrableOn f Q := hf.continuousOn.integrableOn_compact hQc
  have hcU : IntegrableOn (fun _ => U) Q := continuous_const.continuousOn.integrableOn_compact hQc
  have hintU : Integrable (fun y => U - f y) (volume.restrict Q) := hcU.sub hint
  have hnn : 0 ≤ᵐ[volume.restrict Q] fun y => U - f y :=
    (ae_restrict_iff' measurableSet_closedBall).2 (Filter.Eventually.of_forall fun y hy =>
      sub_nonneg.2 (hU y (mem_closedBall_zero_iff.1 hy)))
  have hM := mul_meas_ge_le_integral_of_nonneg hnn hintU (2 * (U + L))
  have hI : ∫ y in Q, (U - f y) = U * volume.real Q - ∫ y in Q, f y := by
    rw [integral_sub hcU hint, setIntegral_const, smul_eq_mul, mul_comm]
  set Bd := {y : Fin d → ℝ | 2 * (U + L) ≤ U - f y} with hBd
  have hBm : MeasurableSet Bd := measurableSet_le measurable_const (measurable_const.sub hf.measurable)
  rw [measureReal_restrict_apply' measurableSet_closedBall, hI] at hM
  have hsplit : volume.real (Q ∩ Bd) + volume.real (Q \ Bd) = volume.real Q :=
    measureReal_inter_add_diff hBm
  have hsub : Q \ Bd ⊆ {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ -(2 * L + U) < f y} := by
    intro y hy
    refine ⟨mem_closedBall_zero_iff.1 hy.1, ?_⟩
    have h2 := hy.2
    simp only [hBd, Set.mem_setOf_eq, not_le] at h2
    linarith
  have hT : volume {y : Fin d → ℝ | ‖y‖ ≤ δ ∧ -(2 * L + U) < f y} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun y hy => mem_closedBall_zero_iff.2 hy.1)
      hQc.measure_lt_top).ne
  have hmono := measureReal_mono hsub hT
  have hBQ : volume.real (Bd ∩ Q) = volume.real (Q ∩ Bd) := by rw [Set.inter_comm]
  have hhalf : volume.real (Q ∩ Bd) ≤ volume.real Q / 2 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < 2 * (U + L))]
  linarith

theorem stabilizer_orbit_walk_iteration {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hW : (lin b : Set _) = stabL W) {Φ : Mat ℂ (g + g) → ℂ} (hΦ : Hol Φ) {η ε δ : ℝ}
    (hη : 0 < η) (hε : 0 ≤ ε) {ρ₀ Cn : ℝ}
    (hnear : ∀ (k X : Mat ℝ (g + g)) (z : ℂ), IsSymplecticMatrix k → IsInSymplecticLieAlgebra X → nm (k * X * k⁻¹) ≤ 1 →
      ‖z‖ ≤ ρ₀ → ∃ k' : Mat ℝ (g + g), IsSymplecticMatrix k' ∧ Sim (cx k * NormedSpace.exp (z • cx X)) (cx k') ∧
        nm (k' * k⁻¹ - 1) ≤ Cn * ‖z‖ ∧
        nm (cx k * NormedSpace.exp (z • cx X) * (cx k)⁻¹ - 1) ≤ 2 * ‖z‖)
    {k₀ : Mat ℝ (g + g)} (hk₀ : IsSymplecticMatrix k₀) {r' r₁ r₂ c₀ c₁ U₀ U₁ Lk : ℝ}
    (hr₁ : 0 < r₁) (hr₁ρ : r₁ ≤ ρ₀) (hr₁C : Cn * r₁ ≤ r') (hr₁2 : 2 * r₁ ≤ r')
    (hr₂ : 0 < r₂) (hr₂ρ : r₂ ≤ ρ₀) (hr₂C : Cn * r₂ ≤ r') (hr₂2 : 2 * r₂ ≤ r')
    (hG₁ : Gain b k₀ r₁ (2 * c₀))
    (hG₂ : ∀ k, IsSymplecticMatrix k → uu b k₀ + c₀ ≤ uu b k → Gain b k r₂ c₁)
    (hlow : -Lk ≤ ε * regularisedLogCubeIntegral Φ b η δ k₀)
    (hup : ∀ (i : ℕ) k, Reach W r' i k₀ k → ε * regularisedLogCubeIntegral Φ b η δ k ≤ U₀ + U₁ * i)
    (hs1 : Lk + U₀ + U₁ ≤ c₀) (hs2 : U₁ ≤ c₁ / 2) (hc₁ : 0 < c₁) :
    ∀ m : ℕ, 1 ≤ m → ∃ k, Reach W r' m k₀ k ∧
      uu b k₀ + ε * regularisedLogCubeIntegral Φ b η δ k₀ + 2 * c₀ + c₁ * ((m : ℝ) - 1)
        ≤ uu b k + ε * regularisedLogCubeIntegral Φ b η δ k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨k', hk', hn1, ⟨T, hT, hn2, hsim⟩, hP⟩ :=
      exists_walk_step_in_stabilizer_orbit hW hΦ (δ := δ) hη hε hnear hk₀ hr₁ hr₁ρ hG₁
    refine ⟨k', (walk_reach_zero W r' k₀).snoc
      ⟨hk₀, hk', hn1.trans hr₁C, T, hT, hn2.trans hr₁2, hsim⟩, ?_⟩
    push_cast
    linarith
  | succ m hm ih =>
    obtain ⟨k, hR, hP⟩ := ih
    have hk := hR.isSymplectic_of_reach hk₀
    have hu := hup m k hR
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hprod : 0 ≤ (c₁ - U₁) * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    have huu : uu b k₀ + c₀ ≤ uu b k := by nlinarith
    obtain ⟨k', hk', hn1, ⟨T, hT, hn2, hsim⟩, hP'⟩ :=
      exists_walk_step_in_stabilizer_orbit hW hΦ (δ := δ) hη hε hnear hk hr₂ hr₂ρ (hG₂ k hk huu)
    refine ⟨k', hR.snoc ⟨hk, hk', hn1.trans hr₂C, T, hT, hn2.trans hr₂2, hsim⟩, ?_⟩
    push_cast
    nlinarith

end MumfordTateTateForms
