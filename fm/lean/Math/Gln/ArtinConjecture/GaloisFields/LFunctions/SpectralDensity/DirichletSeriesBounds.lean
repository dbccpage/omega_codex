import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.SeparateHolomorphy
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {B : Base}

theorem norm_nm_cpow_neg (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) (z : ℂ) : ‖(nm p : ℂ) ^ (-z)‖ = (nm p : ℝ) ^ (-z.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by have := primeNorm_cast_pos hB p; exact_mod_cast this)]; simp

theorem dirichlet_diff (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : B.P → ℂ) (y : ℝ) (hc : Summable fun p => ‖c p‖ * (nm p : ℝ) ^ (-y)) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' p, c p * (nm p : ℂ) ^ (-z)) {z : ℂ | y < z.re} := by
  refine differentiableOn_tsum_of_summable_norm hc (fun p => ?_) (isOpen_lt continuous_const Complex.continuous_re)
    (fun p z hz => ?_)
  · exact (Differentiable.const_mul (Differentiable.const_cpow differentiable_neg (Or.inl (primeNorm_cast_ne_zero hB p))) _).differentiableOn
  · rw [norm_mul, norm_nm_cpow_neg hB]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_primeNorm hB p) (by simp at hz; linarith))
      (norm_nonneg _)

theorem asaiProduct_shift_eq_exp_dirichletSeries (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) (d : B.P → ℂ) (z : ℂ) :
    Apm c (sh d z) = exp (((c : ℤ) : ℂ) * (∑' p, (mu p * d p / (Real.sqrt (deg p) : ℂ)) * (nm p : ℂ) ^ (-z)) +
      (∑' p, (d p * d (bar p)) * (nm p : ℂ) ^ (-(2 * z))) / 2) := by
  unfold Apm
  rw [show pr (sh d z) (sh d z) = pr (sh d (z + z)) d from pairing_shift_shift_eq_add hB d d z z]
  congr 3
  · refine tsum_congr fun p => ?_; unfold sh; ring
  · unfold pr sh; refine tsum_congr fun p => ?_; rw [show z + z = 2 * z by ring]; ring

theorem differentiableAt_asaiProduct_shift (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) {d : B.P → ℂ} {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {z₀ : ℂ} (hz : 1 - θ / 2 < z₀.re) :
    DifferentiableAt ℂ (fun z => Apm c (sh d z)) z₀ := by
  simp_rw [asaiProduct_shift_eq_exp_dirichletSeries hB c d]
  have s1 : Summable fun p => ‖mu p * d p / (Real.sqrt (deg p) : ℂ)‖ * (nm p : ℝ) ^ (-(1 - θ / 2)) := by
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      ((ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hB (θ + (1 - θ / 2)) (by linarith)).mul_left K)
    have h1 : ‖mu p * d p / (Real.sqrt (deg p) : ℂ)‖ ≤ K * (nm p : ℝ) ^ (-θ) := by
      rw [mul_div_right_comm, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)) (by rw [one_mul]; exact hd p)
    rw [neg_add, Real.rpow_add (primeNorm_cast_pos hB p), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have s2 : Summable fun p => ‖d p * d (bar p)‖ * (nm p : ℝ) ^ (-(1 - θ)) := by
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      ((ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hB (θ + θ + (1 - θ)) (by linarith)).mul_left (K * K))
    have hb : nm (bar p) = nm p := (ArtinGaloisProofs.A6Mono.bar_facts hB p).2.1
    have h1 : ‖d p * d (bar p)‖ ≤ (K * (nm p : ℝ) ^ (-θ)) * (K * (nm p : ℝ) ^ (-θ)) := by
      rw [norm_mul]; have := hd (bar p); rw [hb] at this
      exact mul_le_mul (hd p) this (norm_nonneg _) (by positivity)
    rw [neg_add, neg_add, Real.rpow_add (primeNorm_cast_pos hB p), Real.rpow_add (primeNorm_cast_pos hB p)]
    calc ‖d p * d (bar p)‖ * (nm p : ℝ) ^ (-(1 - θ)) ≤ (K * (nm p : ℝ) ^ (-θ)) * (K * (nm p : ℝ) ^ (-θ)) * (nm p : ℝ) ^ (-(1 - θ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have d1 := (dirichlet_diff hB _ _ s1).differentiableAt (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hz)
  have d2 := (dirichlet_diff hB _ _ s2).differentiableAt (x := 2 * z₀)
    (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) (by simp; linarith))
  have d2' : DifferentiableAt ℂ (fun z => ∑' p, (d p * d (bar p)) * (nm p : ℂ) ^ (-(2 * z))) z₀ :=
    d2.comp z₀ ((differentiableAt_id.const_mul 2))
  exact ((d1.const_mul _).add (d2'.div_const 2)).cexp

theorem differentiableAt_pr_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) {d d' : B.P → ℂ} {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (hd' : ∀ p, ‖d' p‖ ≤ K) {z₀ : ℂ} (hz : 1 - θ / 2 < z₀.re) :
    DifferentiableAt ℂ (fun z => pr (sh d z) d') z₀ := by
  have e : ∀ z, pr (sh d z) d' = ∑' p, (d p * d' (bar p)) * (nm p : ℂ) ^ (-z) := fun z => by
    unfold pr sh; refine tsum_congr fun p => ?_; ring
  simp_rw [e]
  have s1 : Summable fun p => ‖d p * d' (bar p)‖ * (nm p : ℝ) ^ (-(1 - θ / 2)) := by
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      ((ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hB (θ + (1 - θ / 2)) (by linarith)).mul_left (K * K))
    rw [norm_mul, neg_add, Real.rpow_add (primeNorm_cast_pos hB p)]
    calc ‖d p‖ * ‖d' (bar p)‖ * (nm p : ℝ) ^ (-(1 - θ / 2)) ≤ (K * (nm p : ℝ) ^ (-θ)) * K * (nm p : ℝ) ^ (-(1 - θ / 2)) := by
          gcongr
          · exact hd p
          · exact hd' _
      _ = _ := by ring
  exact (dirichlet_diff hB _ _ s1).differentiableAt (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hz)

theorem norm_asaiExponent_le (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) (a : B.P → ℂ) (K : ℝ)
    (hs : Summable fun p => ‖a p‖) (hb : ∀ p, ‖a p‖ ≤ K) :
    ‖((c : ℤ) : ℂ) * ∑' p, mu p * a p / (Real.sqrt (deg p) : ℂ) + pr a a / 2‖ ≤ ∑' p, ‖a p‖ + K * ∑' p, ‖a p‖ := by
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul]
    have hc : ‖(((c : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or c with h | h <;> simp [h]
    rw [hc, one_mul]
    have hle : ∀ p, ‖mu p * a p / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖a p‖ := fun p => by
      rw [mul_div_right_comm, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)) (by rw [one_mul])
    have sL : Summable fun p => ‖mu p * a p / (Real.sqrt (deg p) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) hle hs
    exact le_trans (norm_tsum_le_tsum_norm sL) (sL.tsum_le_tsum hle hs)
  · rw [norm_div, Complex.norm_ofNat]
    have hsP : Summable fun p => ‖a p * a (bar p)‖ :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
        (hs.mul_right K)
    have h1 : ‖pr a a‖ ≤ K * ∑' p, ‖a p‖ := by
      unfold pr
      refine le_trans (norm_tsum_le_tsum_norm hsP) ?_
      rw [← tsum_mul_left]
      refine hsP.tsum_le_tsum (fun p => ?_) (hs.mul_left K)
      rw [norm_mul, mul_comm K]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    have h2 : 0 ≤ K * ∑' p, ‖a p‖ := le_trans (norm_nonneg _) h1
    linarith

theorem norm_inv_asaiProduct_le_exp_tsum (hB : B.toPlaces.HasBoundedNormMultiplicity) (c : ℤˣ) (a : B.P → ℂ) (K : ℝ)
    (hs : Summable fun p => ‖a p‖) (hb : ∀ p, ‖a p‖ ≤ K) :
    ‖(Apm c a)⁻¹‖ ≤ Real.exp (∑' p, ‖a p‖ + K * ∑' p, ‖a p‖) := by
  unfold Apm
  rw [← Complex.exp_neg, Complex.norm_exp]
  refine Real.exp_le_exp.2 (le_trans ?_ (norm_asaiExponent_le hB c a K hs hb))
  rw [Complex.neg_re]
  exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)

variable (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form)

theorem cross_eq (hB : B.toPlaces.HasBoundedNormMultiplicity) (hstar : ∀ a, W.dat (B.star (π a)) = st (W.dat (π a)))
    (hDE : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b))) (a b : Fin m) (v : Fin m → ℂ)
    (hz : 0 < (-v a - v b).re) :
    cross W π a b v = exp (pr (sh (W.dat (B.star (π a))) (-v a)) (sh (W.dat (B.star (π b))) (-v b))) := by
  unfold cross
  rw [isEntireRankinSelbergExtension_val W (hDE a b) hz, pairing_shift_shift_eq_add hB, hstar b, show -v a + -v b = -v a - v b by ring]
  rfl

end ArtinGaloisProofs.a12_s4
