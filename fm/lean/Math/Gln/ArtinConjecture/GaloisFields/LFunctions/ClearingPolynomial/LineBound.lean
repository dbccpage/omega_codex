import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.IndependenceSymmetry
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClearingSeriesProduct
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

variable {B : Places}

def cc (a a' : B.P → ℂ) (p : B.P) : ℂ := a p * conj (a' p)

theorem summable_and_two_mul_tsum_norm_shift_le (h : B.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (z : ℂ)
    (ha : Summable fun p => ‖sh a ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2)
    (ha' : Summable fun p => ‖sh a' ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2) :
    Summable (fun p => ‖sh (cc a a') z p‖) ∧ 2 * ∑' p, ‖sh (cc a a') z p‖ ≤
      nsq (sh a ((z.re / 2 : ℝ) : ℂ)) + nsq (sh a' ((z.re / 2 : ℝ) : ℂ)) := by
  have hp : ∀ p, 2 * ‖sh (cc a a') z p‖ ≤
      ‖sh a ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2 + ‖sh a' ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2 := by
    intro p
    have hn : (0 : ℝ) < nm p := by
      have := ArtinGaloisProofs.ClearingLinearPolynomial.two_le_place_norm h p; exact_mod_cast (by omega : 0 < nm p)
    simp only [sh, cc, norm_mul, Complex.norm_conj, ArtinGaloisProofs.ClearingLinearPolynomial.norm_npow h, Complex.ofReal_re]
    rw [show -z.re = -(z.re / 2) + -(z.re / 2) by ring, Real.rpow_add hn]
    nlinarith [two_mul_le_add_sq (‖a p‖ * (nm p : ℝ) ^ (-(z.re / 2))) (‖a' p‖ * (nm p : ℝ) ^ (-(z.re / 2)))]
  have hs : Summable (fun p => ‖sh (cc a a') z p‖) := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) (ha.add ha')
    linarith [hp p, norm_nonneg (sh (cc a a') z p)]
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left, nsq, nsq, ← ha.tsum_add ha']
  exact (hs.mul_left 2).tsum_le_tsum hp (ha.add ha')

theorem summable_norm_sq_sh_off (S : Finset B.V) (a : B.P → ℂ) (u : ℂ) (h : Summable fun p => ‖sh a u p‖ ^ 2) :
    Summable fun p => ‖sh (off S a) u p‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => by
    simp only [sh, off]; split <;> simp [sq_nonneg]) h

theorem len_one (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (h : B.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : (1 : ℝ) ≤ len μ := by
  obtain ⟨-, -, -, h4, -⟩ := hM B h
  exact_mod_cast (h4 μ μ).2.1

theorem len_fin (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (h : B.HasBoundedNormMultiplicity) (Y : ℝ) : {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite :=
  ((hM B h).2.1 Y).2

theorem expand (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (h : B.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (z : ℂ)
    (hs : Summable fun p => ‖sh (cc a a') z p‖) :
    HasSum (fun μ : B.P →₀ ℕ => mono (cc a a') μ / (fact μ : ℂ) * (len μ : ℂ) ^ (-z))
      (D (sh a z) (st a')) ∧
    HasSum (fun μ : B.P →₀ ℕ => ‖mono (cc a a') μ / (fact μ : ℂ) * (len μ : ℂ) ^ (-z)‖)
      (Real.exp (∑' p, ‖sh (cc a a') z p‖)) := by
  obtain ⟨hb, -, -, -, hsh, -, -, he⟩ := hM B h
  obtain ⟨h1, h2⟩ := he _ hs
  have eD : D (sh a z) (st a') = exp (∑' p, sh (cc a a') z p) := by
    unfold D pr
    refine congrArg exp (tsum_congr fun p => ?_)
    simp only [sh, st, (hb p).1, cc]
    ring
  simp only [hsh] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [eD]
    exact h1.congr_fun fun μ => by ring
  · exact h2.congr_fun fun μ => by rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast]; ring

variable {B : Base}

theorem Fs_eq_sum (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (h : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (η : ℝ → ℂ) (H j : ℝ)
    (hη : ∀ ν, η ν ≠ 0 → ν ≤ H) :
    SmoothedCoefficientSum a a' η j = ∑ μ ∈ (len_fin hM h (Real.exp (j + H))).toFinset,
      mono (cc a a') μ / (fact μ : ℂ) * η (Real.log (len μ) - j) := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  have h1 : η (Real.log (len μ) - j) ≠ 0 := fun e => hμ (by simp [e])
  show (len μ : ℝ) ≤ _
  rw [← Real.exp_log (lt_of_lt_of_le one_pos (len_one hM h μ))]
  exact Real.exp_le_exp.2 (by linarith [hη _ h1])

theorem Fs_smul (a a' : B.P → ℂ) (η : ℝ → ℂ) (s : ℂ) (j : ℝ) :
    SmoothedCoefficientSum a a' (fun ν => s * η ν) j = s * SmoothedCoefficientSum a a' η j := by
  unfold SmoothedCoefficientSum
  rw [mul_finsum]
  exact finsum_congr fun μ => by ring

theorem Fs_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (h : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (η : ℝ → ℂ) (H j b x : ℝ) (hx : 0 < x)
    (hη : ∀ ν, η ν ≠ 0 → ν ≤ H) (hb : ∀ ν, ‖η ν‖ ≤ b)
    (hs : Summable fun p => ‖sh (cc a a') x p‖) :
    ‖SmoothedCoefficientSum a a' η j‖ ≤ b * Real.exp (x * (j + H)) * Real.exp (∑' p, ‖sh (cc a a') x p‖) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  rw [Fs_eq_sum hM h a a' η H j hη]
  have h2 := (expand hM h a a' x hs).2
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_hasSum
    (len_fin hM h (Real.exp (j + H))).toFinset (fun μ _ => norm_nonneg _) h2) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [Set.Finite.mem_toFinset] at hμ
  have hl : 0 < len μ := by
    have := len_one hM h μ
    have : (0 : ℝ) < len μ := by linarith
    exact_mod_cast this
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hl, Complex.neg_re, Complex.ofReal_re,
    Real.rpow_neg (Nat.cast_nonneg _)]
  have h3 : (len μ : ℝ) ^ x ≤ Real.exp (x * (j + H)) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hμ hx.le
  have h4 : (0 : ℝ) < (len μ : ℝ) ^ x := by positivity
  have h5 : 1 ≤ Real.exp (x * (j + H)) * ((len μ : ℝ) ^ x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h4]; linarith
  have h6 := hb (Real.log (len μ) - j)
  calc ‖mono (cc a a') μ / (fact μ : ℂ)‖ * ‖η (Real.log (len μ) - j)‖
      ≤ ‖mono (cc a a') μ / (fact μ : ℂ)‖ * b * 1 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
    _ ≤ ‖mono (cc a a') μ / (fact μ : ℂ)‖ * b * (Real.exp (x * (j + H)) * ((len μ : ℝ) ^ x)⁻¹) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (norm_nonneg _) hb0)
    _ = _ := by ring

end ArtinGaloisProofs.ClearingSeriesProduct
