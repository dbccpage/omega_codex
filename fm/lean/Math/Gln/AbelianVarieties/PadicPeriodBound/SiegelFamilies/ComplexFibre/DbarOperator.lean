import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.FourierSeries

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace J
variable {d g : ℕ} {a b : (Fin d → ℤ) → ℂ}

theorem Rap.mul (h : Rap a) {K : ℝ} (hb : ∀ m, ‖b m‖ ≤ K * wt m * ‖a m‖) : Rap b := fun N => by
  obtain ⟨C, hC⟩ := h (N + 1)
  refine ⟨|K| * C, fun m => ?_⟩
  have := (wt_pos m).le
  calc _ ≤ wt m ^ N * (|K| * wt m * ‖a m‖) := by
        gcongr; exact (hb m).trans (by gcongr; exact le_abs_self K)
    _ = |K| * (wt m ^ (N + 1) * ‖a m‖) := by ring
    _ ≤ _ := by gcongr; exact hC m
theorem Rap.sum (h : Rap a) : Summable fun m => ‖a m‖ := by
  obtain ⟨C, hC⟩ := h 1
  have s : Summable fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹ := by
    refine .of_norm_bounded_eventually (Real.summable_one_div_int_pow.2 one_lt_two) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
    have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ this (by linarith)
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) ((summable_prod_coordinates (fun _ => by positivity) s d).mul_right C)
  rw [Finset.prod_inv_distrib]
  exact (le_inv_mul_iff₀ (wt_pos m)).2 (by simpa using hC m)
theorem lam_le (m : Fin d → ℤ) : ‖lam m‖ ≤ 2 * Real.pi * d * wt m := by
  have := (wt_pos m).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : ‖∑ i, (m i : ℂ) * x i‖ ≤ ∑ _i : Fin d, wt m * ‖x‖ := norm_sum_le_of_le _ fun i _ => by
    rw [norm_mul, norm_intCast, norm_real]
    gcongr
    exacts [le_wt m i, norm_le_pi_norm x i]
  have p : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [Real.pi_pos.le]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at e
  rw [lam_ap, norm_mul, p, mul_assoc (2 * Real.pi), mul_assoc (2 * Real.pi), mul_assoc (d : ℝ)]
  gcongr
def ser (a : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ := ∑' m, a m * (chi m).1 x
theorem Rap.sm (h : Rap a) (x) : Summable fun m => a m * (chi m).1 x :=
  .of_norm_bounded h.sum fun m => by rw [norm_mul, chi_norm, mul_one]
theorem Rap.lam (h : Rap a) (u) : Rap fun m => lam m u * a m := h.mul (K := 2 * Real.pi * d * ‖u‖) fun m => by
  rw [norm_mul, mul_right_comm _ ‖u‖]
  gcongr
  exact ((J.lam m).le_opNorm u).trans (by gcongr; exact lam_le m)
theorem Rap.der (h : Rap a) (x) : DifferentiableAt ℝ (ser a) x ∧ ∀ u, fderiv ℝ (ser a) x u = ser (fun m => J.lam m u * a m) x := by
  have s := (h.mul (b := fun m => ‖J.lam m‖ * a m) (K := 2 * Real.pi * d) fun m => by
    rw [norm_mul, norm_real, norm_norm]; gcongr; exact lam_le m).sum
  have n : ∀ m x, ‖a m • (chi m).1 x • J.lam m‖ ≤ ‖‖J.lam m‖ * a m‖ := fun m x => by
    simp [norm_smul, chi_norm, mul_comm]
  have := hasFDerivAt_tsum s (fun m x => (chi_has m x).const_mul (a m)) n (h.sm 0) x
  refine ⟨this.differentiableAt, fun u => ?_⟩
  rw [show fderiv ℝ (ser a) x = _ from this.fderiv]
  refine ((ContinuousLinearMap.apply ℝ ℂ u).map_tsum (.of_norm_bounded s (n · x))).trans (tsum_congr fun m => ?_)
  simp; ring
theorem Rap.mem (h : Rap a) : ser a ∈ SmoothPeriodicFunctions d := by
  refine ⟨contDiff_infty.2 fun n => ?_, fun l x => tsum_congr fun m => by rw [(chi m).2.2]⟩
  induction n generalizing a with
  | zero => exact contDiff_zero.2 (Differentiable.continuous fun x => (h.der x).1)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun x => (h.der x).1, by simp, fun u => ?_⟩
    simp only [fun x => (h.der x).2 u]
    exact ih (h.lam u)
theorem ser_co (F : SmoothPeriodicFunctions d) (x) : ser (co · F) x = F.1 x := by
  have := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ds F) (by
    simpa only [co_eq] using (fourierCoeff_rapidDecay F).sum.of_norm) (unitTorusProjection x)).tsum_eq
  simp only [← co_eq, ← descend_character_eq_mFourier, descend_unitTorusProjection] at this
  exact this

variable (p q : Fin g → Fin d → ℝ)
def db (k : Fin g) (F : SmoothPeriodicFunctions d) : SmoothPeriodicFunctions d := (1 / 2 : ℂ) • (dd (p k) F + I • dd (q k) F)
theorem mean_dbar_eq_zero (k) (F : SmoothPeriodicFunctions d) : mn (db p q k F) = 0 := by simp [db, mean_directionalDeriv_eq_zero]
theorem solve (h : ∀ u, ∃ v : Fin g → ℂ, u = ∑ k, ((v k).re • p k + (v k).im • q k)) (f : Fin g → SmoothPeriodicFunctions d)
    (c : ∀ k l, db p q k (f l) = db p q l (f k)) : ∃ (a : Fin g → ℂ) (H : SmoothPeriodicFunctions d), ∀ k x, (f k).1 x = a k + (db p q k H).1 x := by
  let μ := fun k m => (1 / 2 : ℂ) * (lam m (p k) + I * lam m (q k))
  have e : ∀ k m F, co m (db p q k F) = μ k m * co m F := fun k m F => by
    simp only [db, map_smul, map_add, fourierCoeff_directionalDeriv, smul_eq_mul, μ]; ring
  choose v hv using fun i => h (Pi.single i 1)
  have low : ∀ m : Fin d → ℤ, m ≠ 0 → ∃ k, 1 ≤ (g * ‖v‖ + 1) * ‖μ k m‖ := fun m hm => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
    by_contra! H
    let ν := fun k => ((zr m ⬝ᵥ p k : ℝ) + I * (zr m ⬝ᵥ q k : ℝ) : ℂ)
    have a : ∀ k, ‖ν k‖ ≤ ‖μ k m‖ := fun k => by
      have : μ k m = Real.pi * I * ν k := by simp [μ, ν, lam_ap, dotProduct, zr]; ring
      rw [this, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      nlinarith [Real.pi_gt_three, norm_nonneg (ν k)]
    have b : (m i : ℝ) = ∑ k, ((starRingEnd ℂ) (v i k) * ν k).re := by
      have := congrArg (zr m ⬝ᵥ ·) (hv i)
      simp only [dotProduct_single, dotProduct_sum, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_one] at this
      simpa [ν, zr] using this
    have c : (g * ‖v‖ + 1) * |(m i : ℝ)| ≤ ∑ _k : Fin g, ‖v‖ := by
      rw [b]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have s : |((starRingEnd ℂ) (v i k) * ν k).re| ≤ ‖v‖ * ‖μ k m‖ := (abs_re_le_norm _).trans (by
        rw [norm_mul, norm_conj]
        gcongr
        exacts [(norm_le_pi_norm _ k).trans (norm_le_pi_norm v i), a k])
      calc _ ≤ (g * ‖v‖ + 1) * (‖v‖ * ‖μ k m‖) := by gcongr
        _ = ‖v‖ * ((g * ‖v‖ + 1) * ‖μ k m‖) := by ring
        _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (H k).le
    have o : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at c
    nlinarith [mul_nonneg (Nat.cast_nonneg g) (norm_nonneg v)]
  choose κ hκ using low
  have ne : ∀ m h, μ (κ m h) m ≠ 0 := fun m h z => by have := hκ m h; rw [z, norm_zero, mul_zero] at this; linarith
  let s := fun m => if h : m = 0 then 0 else co m (f (κ m h)) / μ (κ m h) m
  have rs : Rap s := fun N => by
    choose C hC using fun k => fourierCoeff_rapidDecay (f k) N
    refine ⟨(g * ‖v‖ + 1) * ‖C‖, fun m => ?_⟩
    simp only [s]
    split_ifs with h
    · rw [norm_zero, mul_zero]; positivity
    · rw [norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 (ne m h)), mul_right_comm]
      exact (hC _ m).trans (((le_abs_self _).trans (norm_le_pi_norm C _)).trans (le_mul_of_one_le_left (norm_nonneg _) (hκ m h)))
  refine ⟨fun k => co 0 (f k), ⟨_, rs.mem⟩, fun k x => ?_⟩
  change _ = _ + 1 / 2 * (fderiv ℝ (ser s) x (p k) + I * fderiv ℝ (ser s) x (q k))
  rw [← ser_co, (rs.der x).2, (rs.der x).2, ser, ser, ser, ← tsum_mul_left, ← ((rs.lam _).sm x).tsum_add (((rs.lam _).sm x).mul_left _),
    ← tsum_mul_left, ((fourierCoeff_rapidDecay _).sm x).tsum_eq_add_tsum_ite 0]
  congr 1
  · simp [chi, lam_ap]
  · refine tsum_congr fun m => ?_
    simp only [s]
    split_ifs with h
    · simp
    · have := congrArg (co m) (c k (κ m h))
      rw [e, e] at this
      have n := ne m h
      rw [← mul_div_cancel_left₀ (co m (f k)) n, ← this]
      generalize μ (κ m h) m = y
      simp only [μ]; ring

theorem re_im (v : Fin g → ℂ) : v = ∑ k, ((v k).re • (Pi.single k 1 : Fin g → ℂ) + (v k).im • (Pi.single k I : Fin g → ℂ)) := by
  ext j; simp [Pi.single_apply, Finset.sum_add_distrib]
theorem exists_iso {P : Matrix (Fin g) (Fin (g + g)) ℂ} (h : ∀ v, ∃ x, P *ᵥ rc x = v) :
    ∃ e : (Fin (g + g) → ℝ) ≃L[ℝ] (Fin g → ℂ), ∀ x, e x = P *ᵥ rc x := by
  let L : (Fin (g + g) → ℝ) →ₗ[ℝ] (Fin g → ℂ) := ⟨⟨fun x => P *ᵥ rc x, fun x y => by
    rw [← mulVec_add]; congr 1; ext; simp [rc]⟩, fun c x => by
    ext; simp [rc, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]⟩
  have d : Module.finrank ℝ (Fin (g + g) → ℝ) = Module.finrank ℝ (Fin g → ℂ) := by
    simp [Module.finrank_pi_fintype, mul_two]
  exact ⟨(LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).2 h, h⟩).toContinuousLinearEquiv,
    fun _ => rfl⟩
theorem realToComplexVec_intToRealVec (m : Fin d → ℤ) : rc (zr m) = zc m := by ext; simp [rc, zr, zc]
end J

open J in
theorem dbarRow_of : DbarRow := by
  intro g P h Q f hf
  obtain ⟨e, he⟩ := exists_iso h
  let F : Fin g → SmoothPeriodicFunctions (g + g) := fun k => ⟨f k ∘ e, (hf k).1.comp e.contDiff, fun m x => by
    simp only [Function.comp, map_add, he (zr m), realToComplexVec_intToRealVec, (hf k).2]⟩
  let p := fun k => e.symm (Pi.single k 1)
  let q := fun k => e.symm (Pi.single k I)
  have D : ∀ k (G : SmoothPeriodicFunctions (g + g)) v, dbar k (G.1 ∘ e.symm) v = (db p q k G).1 (e.symm v) := fun k G v => by
    rw [dbar, e.symm.comp_right_fderiv, div_eq_inv_mul, ← one_div]; rfl
  have E : ∀ k, f k = (F k).1 ∘ e.symm := fun k => by ext; simp [F]
  refine ⟨fun a ha => ?_, fun c => ?_⟩
  · have : ∑ k, db p q k (F k) = a • 1 := by
      ext x
      have := ha (e x)
      simp only [E, D, e.symm_apply_apply] at this
      simpa using this
    simpa [mean_dbar_eq_zero, meanValue_one] using (congrArg mn this).symm
  · obtain ⟨a, H, hH⟩ := solve p q (fun u => ⟨e u, by simpa [p, q] using congrArg e.symm (re_im (e u))⟩) F fun k l => by
      ext x
      simpa only [E, D, e.symm_apply_apply] using congrFun (c k l) (e x)
    refine ⟨a, H.1 ∘ e.symm, ⟨H.2.1.comp e.symm.contDiff, fun m v => ?_⟩, fun k v => by rw [D, ← hH, E]; rfl⟩
    rw [← realToComplexVec_intToRealVec, ← he, Function.comp, map_add, e.symm_apply_apply, H.2.2]; rfl

end MumfordTateTateForms.LG.LevelRing
