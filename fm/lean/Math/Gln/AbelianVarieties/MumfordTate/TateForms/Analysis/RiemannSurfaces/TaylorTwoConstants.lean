import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.RiemannSurfaces.CocompactSurface

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V

theorem tay_congr {φ ψ : ℂ → ℂ} (h : φ =ᶠ[𝓝 0] ψ) : tay φ = tay ψ := by
  ext j; simp only [tay, coeff_mk, h.iteratedDeriv_eq j]
theorem tay_add {φ ψ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (k : AnalyticAt ℂ ψ 0) :
    tay (fun w => φ w + ψ w) = tay φ + tay ψ := by
  ext j; simp only [tay, coeff_mk, map_add]
  rw [iteratedDeriv_fun_add h.contDiffAt k.contDiffAt, add_div]
theorem tay_mul {φ ψ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (k : AnalyticAt ℂ ψ 0) :
    tay (fun w => φ w * ψ w) = tay φ * tay ψ := by
  ext j
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [tay, coeff_mk]
  have := iteratedDeriv_mul (n := j) h.contDiffAt k.contDiffAt
  change iteratedDeriv j (φ * ψ) 0 / _ = _
  rw [this, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have a : ((i.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have b : (((j - i).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (j - i).factorial_ne_zero
  have c : ((j.choose i : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).ne'
  rw [← e]; push_cast; field_simp
theorem tay_const (c : ℂ) : tay (fun _ => c) = C c := by
  ext j; simp only [tay, coeff_mk, iteratedDeriv_const, coeff_C]
  split_ifs with h <;> simp [h]
theorem tay_id : tay (fun w => w) = PowerSeries.X := by
  ext j; simp only [tay, coeff_mk, coeff_X]
  change iteratedDeriv j id 0 / _ = _
  rw [iteratedDeriv_id]
  split_ifs with h h' <;> simp_all
theorem tay_pow {φ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (k : ℕ) : tay (fun w => φ w ^ k) = tay φ ^ k := by
  induction k with
  | zero => simpa using tay_const 1
  | succ k ih => simp only [pow_succ]; rw [tay_mul (h.fun_pow k) h, ih]
theorem tay_series {φ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) :
    HasFPowerSeriesAt φ (FormalMultilinearSeries.ofScalars ℂ fun j => coeff j (tay φ)) 0 := by
  simpa only [tay, coeff_mk] using h.hasFPowerSeriesAt
theorem tay_inj {φ ψ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (k : AnalyticAt ℂ ψ 0) (e : tay φ = tay ψ) :
    φ =ᶠ[𝓝 0] ψ := by
  have a := tay_series h
  rw [e] at a
  filter_upwards [a.eventually_hasSum, (tay_series k).eventually_hasSum] with w x y
  simpa using x.unique y
theorem tay_dvd {φ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (D : ℕ) : (∀ j < D, coeff j (tay φ) = 0) ↔
    ∃ ψ, AnalyticAt ℂ ψ 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), φ w = w ^ D * ψ w := by
  have key : ∀ (k : ℕ) ψ, AnalyticAt ℂ ψ 0 → (∀ᶠ w in 𝓝 (0 : ℂ), φ w = w ^ k * ψ w) →
      tay φ = PowerSeries.X ^ k * tay ψ := fun k ψ a b => by
    rw [tay_congr b, tay_mul (by fun_prop) a, tay_pow (φ := fun w => w) analyticAt_id, tay_id]
  constructor
  · intro z
    have := natCast_le_analyticOrderAt h (n := D)
    simp only [sub_zero, smul_eq_mul] at this
    rw [← this]
    by_contra lt
    rw [not_le] at lt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 lt.ne_top
    obtain ⟨g, a, b, c⟩ := h.analyticOrderAt_eq_natCast.1 hk.symm
    simp only [sub_zero, smul_eq_mul] at c
    have e := z k (by rw [← hk] at lt; exact_mod_cast lt)
    rw [key k g a c, coeff_X_pow_mul'] at e
    simp [tay] at e
    exact b e
  · rintro ⟨ψ, a, b⟩ j hj
    rw [key D ψ a b, coeff_X_pow_mul', if_neg (by omega)]
theorem tay_cauchy' {φ : ℂ → ℂ} {z : ℂ} {R b : ℝ} (hR : 0 < R) (h : AnalyticOnNhd ℂ φ (closedBall z R))
    (hb : ∀ w ∈ closedBall z R, ‖φ w‖ ≤ b) (j : ℕ) :
    ‖iteratedDeriv j φ z / j.factorial‖ ≤ b / R ^ j := by
  have d : DiffContOnCl ℂ φ (ball z R) :=
    DifferentiableOn.diffContOnCl (by rw [closure_ball _ hR.ne']; exact h.differentiableOn)
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR d
    fun w hw => hb w (sphere_subset_closedBall hw)
  have a : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ a]
  refine this.trans_eq (by ring)
theorem tay_cauchy {φ : ℂ → ℂ} {R b : ℝ} (hR : 0 < R) (h : AnalyticOnNhd ℂ φ (closedBall 0 R))
    (hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ w‖ ≤ b) (j : ℕ) : ‖coeff j (tay φ)‖ ≤ b / R ^ j := by
  simpa only [tay, coeff_mk] using tay_cauchy' hR h hb j
theorem tay_hasSum {φ : ℂ → ℂ} {R : ℝ} (h : AnalyticOnNhd ℂ φ (ball 0 R)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) R) : HasSum (fun j => coeff j (tay φ) * w ^ j) (φ w) := by
  convert Complex.hasSum_taylorSeries_on_ball h.differentiableOn hw using 2 with j
  simp only [tay, coeff_mk, sub_zero, smul_eq_mul]; ring
theorem rad_of_bound {p : PowerSeries ℂ} {H ρ : ℝ} (hρ : 0 < ρ) (h : ∀ j, ‖coeff j p‖ ≤ H / ρ ^ j) :
    Rad ρ p := by
  lift ρ to NNReal using hρ.le
  set q := FormalMultilinearSeries.ofScalars ℂ fun j => coeff j p with hq
  have le : (ρ : ENNReal) ≤ q.radius := q.le_radius_of_bound H fun j => by
    rw [hq, FormalMultilinearSeries.ofScalars_norm]
    exact (le_div_iff₀ (by positivity)).1 (h j)
  have pos : (0 : ENNReal) < ρ := by exact_mod_cast hρ
  have s := (q.hasFPowerSeriesOnBall (pos.trans_le le)).mono pos le
  refine ⟨q.sum, ?_, ?_⟩
  · simpa using s.analyticOnNhd
  · have e := (tay_series s.analyticAt).eq_formalMultilinearSeries s.hasFPowerSeriesAt
    ext j
    have := congrArg (fun r : FormalMultilinearSeries ℂ ℂ ℂ => r.coeff j) e
    simpa [hq] using this
theorem two_const {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
    ∀ (φ : ℂ → ℂ) (z : ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → AnalyticOnNhd ℂ φ (closedBall z (3 * R)) →
    (∀ w ∈ closedBall z ρ, ‖φ w‖ ≤ a) → (∀ w ∈ closedBall z (3 * R), ‖φ w‖ ≤ b) →
    ∀ w ∈ closedBall z R, ‖φ w‖ ≤ 2 * a ^ θ * b ^ (1 - θ) := by
  have R0 : 0 < R := hρ.trans_le hR
  have ct : ContinuousAt (fun θ : ℝ => ρ ^ θ * (3 * R) ^ (1 - θ)) 0 :=
    (Real.continuousAt_const_rpow hρ.ne').mul
      (continuousAt_const.rpow (by fun_prop) (Or.inl (by positivity)))
  have ev : ∀ᶠ θ : ℝ in 𝓝 0, 2 * R < ρ ^ θ * (3 * R) ^ (1 - θ) :=
    ct.eventually (lt_mem_nhds (by simp; linarith))
  obtain ⟨θ, ⟨h2, h1⟩, h0⟩ := (((ev.and (gt_mem_nhds one_pos)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have h0 : 0 < θ := h0
  refine ⟨θ, h0, h1.le, fun φ z a b ha hb an ba bb w hw => ?_⟩
  have hs := Complex.hasSum_taylorSeries_on_ball (an.differentiableOn.mono ball_subset_closedBall)
    (closedBall_subset_ball (by linarith) hw)
  have hg := hasSum_geometric_two.mul_left (a ^ θ * b ^ (1 - θ))
  rw [← hs.tsum_eq]
  refine (tsum_of_norm_bounded hg fun j => ?_).trans_eq (by ring)
  have c1 := tay_cauchy' hρ (an.mono (closedBall_subset_closedBall (by linarith))) ba j
  have c2 := tay_cauchy' (by positivity) an bb j
  set x := ‖iteratedDeriv j φ z / j.factorial‖ with hx
  have x0 : 0 ≤ x := norm_nonneg _
  have c3 : x ≤ a ^ θ * b ^ (1 - θ) / (2 * R) ^ j := by
    calc x = x ^ θ * x ^ (1 - θ) := by rw [← Real.rpow_add' x0 (by simp)]; simp
      _ ≤ (a / ρ ^ j) ^ θ * (b / (3 * R) ^ j) ^ (1 - θ) := by
        gcongr
      _ = a ^ θ * b ^ (1 - θ) / (ρ ^ θ * (3 * R) ^ (1 - θ)) ^ j := by
        rw [Real.div_rpow ha (by positivity), Real.div_rpow hb (by positivity), mul_pow (ρ ^ θ),
          Real.rpow_pow_comm hρ.le, Real.rpow_pow_comm (by positivity)]
        ring
      _ ≤ _ := by gcongr
  have e : ‖(j.factorial : ℂ)⁻¹ • (w - z) ^ j • iteratedDeriv j φ z‖ = x * ‖w - z‖ ^ j := by
    rw [hx, ← norm_pow, ← norm_mul]; congr 1; simp only [smul_eq_mul]; ring
  have hw' : ‖w - z‖ ≤ R := mem_closedBall_iff_norm.1 hw
  rw [e]
  calc x * ‖w - z‖ ^ j ≤ a ^ θ * b ^ (1 - θ) / (2 * R) ^ j * R ^ j := by gcongr
    _ = _ := by rw [mul_pow, one_div, inv_pow]; field_simp

end MumfordTateTateForms.V
