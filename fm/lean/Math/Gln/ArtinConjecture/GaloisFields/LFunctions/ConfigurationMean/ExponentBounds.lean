import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.SquareSummability
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

theorem log_X_eq_mul_log_T {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : Real.log (W.X i) = W.N * Real.log (W.T i) := by
  simp [TowerWithFamilies.X, Real.log_pow]

theorem E_bound {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (n₀ m : ℕ) (y₀ : ℝ) (j : ℤ) (hT : 1 < W.T i) (hy : 0 ≤ y₀)
    (hj : ((n₀ : ℝ) + 1) * j ≤ Real.log (W.X i) / 20) (hj0 : 0 ≤ j) :
    Real.exp (2 * (2 * W.ι i * j * (hh B n₀ : ℝ) + (2 * y₀ + 2 * W.ι i - 2 * W.ι i) * j * ((m * n₀ : ℕ) : ℝ))) ≤
      Real.exp (8 * (aa B + 1) * W.N) * W.X i ^ (y₀ * (m / 5)) := by
  have hL : 0 < Real.log (W.T i) := Real.log_pos hT
  have hX : 0 < W.X i := by simp only [TowerWithFamilies.X]; exact pow_pos (by linarith) _
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [log_X_eq_mul_log_T] at hj ⊢
  have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
  have hι : W.ι i = 1 / Real.log (W.T i) := rfl
  simp only [hh]
  push_cast
  rw [hι]
  set L := Real.log (W.T i)
  set N := (W.N : ℝ)
  have e1 : 2 * (2 * (1 / L) * j * (40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1))) = 160 * (aa B + 1) * (((n₀ : ℝ) + 1) * j) / L := by
    field_simp; ring
  have e2 : 160 * ((aa B : ℝ) + 1) * (((n₀ : ℝ) + 1) * j) / L ≤ 8 * (aa B + 1) * N := by
    rw [div_le_iff₀ hL]
    have : ((n₀ : ℝ) + 1) * j ≤ N * L / 20 := hj
    have ha : (0 : ℝ) ≤ aa B + 1 := by positivity
    nlinarith
  have e3 : 2 * ((2 * y₀ + 2 * (1 / L) - 2 * (1 / L)) * j * ((m : ℝ) * n₀)) ≤ N * L * (y₀ * (m / 5)) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn : (n₀ : ℝ) * j ≤ ((n₀ : ℝ) + 1) * j := by nlinarith
    have : 2 * ((2 * y₀ + 2 * (1 / L) - 2 * (1 / L)) * j * ((m : ℝ) * n₀)) = 4 * y₀ * m * ((n₀ : ℝ) * j) := by ring
    rw [this]
    have h2 : 4 * y₀ * m * ((n₀ : ℝ) * j) ≤ 4 * y₀ * m * (N * L / 20) := by
      apply mul_le_mul_of_nonneg_left (hn.trans hj) (by positivity)
    linarith
  rw [mul_add, e1]
  linarith

theorem I_bound {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (h : ℕ) (y₀ e₄ x : ℝ) (hT : Real.exp 1 ≤ W.T i) (he : 0 ≤ e₄)
    (hy : 0 < y₀) (hx0 : 0 ≤ x) (hx : x ≤ y₀ + W.ι i) (hyι : y₀ + W.ι i ≤ 1) :
    ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * (W.T i ^ e₄) ^ (3 * y₀ + W.ι i) *
        ((1 + ArtinGalois.A9.lX W i / 20 + ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) * Real.exp (x * (1 + ArtinGalois.A9.lX W i / 20))) /
        (3 * y₀ + W.ι i) ≤
      W.T i ^ (e₄ * (3 * y₀ + 1)) * ((2 * aa B + 5) * (W.N + 1) * W.T i) * Real.exp (1 + W.N / 20) *
        W.X i ^ (y₀ / 20) / (3 * y₀) := by
  have hT1 : 1 < W.T i := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hT
  have hT0 : 0 < W.T i := by linarith
  have hL1 : 1 ≤ Real.log (W.T i) := by rw [Real.le_log_iff_exp_le hT0]; exact hT
  have hLpos : 0 < Real.log (W.T i) := by linarith
  have hι0 : 0 < W.ι i := by simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; positivity
  have hι1 : W.ι i ≤ 1 := by simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; rw [div_le_one hLpos]; exact hL1
  have hX : 0 < W.X i := by simp only [TowerWithFamilies.X]; exact pow_pos hT0 _
  have hlX : ArtinGalois.A9.lX W i = W.N * Real.log (W.T i) := log_X_eq_mul_log_T W i
  have hιlX : W.ι i * ArtinGalois.A9.lX W i = W.N := by
    rw [hlX]; simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; field_simp
  have ha : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ W.N := Nat.cast_nonneg _
  have hlX0 : 0 ≤ ArtinGalois.A9.lX W i := by rw [hlX]; positivity
  have c1 : ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have c2 : (W.T i ^ e₄) ^ (3 * y₀ + W.ι i) ≤ W.T i ^ (e₄ * (3 * y₀ + 1)) := by
    rw [← Real.rpow_mul hT0.le]
    apply Real.rpow_le_rpow_of_exponent_le hT1.le
    nlinarith
  have c3 : 1 + ArtinGalois.A9.lX W i / 20 + ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) ≤ (2 * aa B + 5) * (W.N + 1) * W.T i := by
    have hlog : Real.log (W.T i) ≤ W.T i := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
    have : ArtinGalois.A9.lX W i ≤ W.N * W.T i := by rw [hlX]; exact mul_le_mul_of_nonneg_left hlog hN
    nlinarith
  have c4 : Real.exp (x * (1 + ArtinGalois.A9.lX W i / 20)) ≤ Real.exp (1 + W.N / 20) * W.X i ^ (y₀ / 20) := by
    rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : x * (1 + ArtinGalois.A9.lX W i / 20) ≤ (y₀ + W.ι i) * (1 + ArtinGalois.A9.lX W i / 20) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    have : (y₀ + W.ι i) * (1 + ArtinGalois.A9.lX W i / 20) = y₀ + W.ι i + y₀ * ArtinGalois.A9.lX W i / 20 + W.ι i * ArtinGalois.A9.lX W i / 20 := by
      ring
    rw [hιlX] at this
    simp only [ArtinGalois.A9.lX] at *
    nlinarith
  have c5 : 1 / (3 * y₀ + W.ι i) ≤ 1 / (3 * y₀) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have p1 : 0 ≤ (1 + ArtinGalois.A9.lX W i / 20 + ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) := by positivity
  rw [div_eq_mul_one_div, div_eq_mul_one_div (W.T i ^ (e₄ * (3 * y₀ + 1)) * _ * _ * _)]
  have q1 : ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ * (W.T i ^ e₄) ^ (3 * y₀ + W.ι i) ≤ W.T i ^ (e₄ * (3 * y₀ + 1)) := by
    calc _ ≤ 1 * W.T i ^ (e₄ * (3 * y₀ + 1)) := by gcongr
      _ = _ := one_mul _
  have q2 : (1 + ArtinGalois.A9.lX W i / 20 + ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) * Real.exp (x * (1 + ArtinGalois.A9.lX W i / 20)) ≤
      (2 * aa B + 5) * (W.N + 1) * W.T i * (Real.exp (1 + W.N / 20) * W.X i ^ (y₀ / 20)) := by
    gcongr
  calc _ ≤ W.T i ^ (e₄ * (3 * y₀ + 1)) * ((2 * aa B + 5) * (W.N + 1) * W.T i * (Real.exp (1 + W.N / 20) *
        W.X i ^ (y₀ / 20))) * (1 / (3 * y₀)) := by gcongr
    _ = _ := by ring

end ArtinGaloisProofs.NonemptyConfigurationTerms
