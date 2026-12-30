import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.Approximation
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.TwistedNonvanishingTowers₂

theorem im_zero_div {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a / b).im = 0 := by
  rw [Complex.div_im, ha, hb]; ring

theorem im_zero_mul {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by
  rw [Complex.mul_im, ha, hb]; ring

theorem im_zero_prod {n : ℕ} (f : Fin n → ℂ) (h : ∀ i, (f i).im = 0) : (∏ i, f i).im = 0 := by
  refine Finset.prod_induction f (fun z => z.im = 0) (fun a b ha hb => im_zero_mul ha hb) (by simp)
    fun i _ => h i

section angle2
variable {r : ℕ}

theorem angle_in (θ θp Q Qp ϑ ϑp : Option (Fin r) → ℝ) (μ : Option (Fin r) → Multiset ℂ)
    (J Jp : Option (Fin r) → ℕ) (α : ∀ ι, Fin (J ι) → ℂ) (qq : ∀ ι, Fin (J ι) → ℕ)
    (αp : ∀ ι, Fin (Jp ι) → ℂ) (qqp : ∀ ι, Fin (Jp ι) → ℕ) (G Gp : Option (Fin r) → ℂ → ℂ)
    (hQ : ∀ ι, 0 < Q ι) (hQp : ∀ ι, 0 < Qp ι)
    (hqq : ∀ ι i, 2 ≤ qq ι i) (hα : ∀ ι i, ‖α ι i‖ ≤ (qq ι i : ℝ) ^ (-ϑ ι)) (hϑ : ∀ ι, 0 < ϑ ι)
    (hqqp : ∀ ι i, 2 ≤ qqp ι i) (hαp : ∀ ι i, ‖αp ι i‖ ≤ (qqp ι i : ℝ) ^ (-ϑp ι)) (hϑp : ∀ ι, 0 < ϑp ι)
    (h : ℂ → ℂ) (y : ℝ)
    (hreal : ∀ ι, (Lam (θ ι) (Q ι) (μ ι) (α ι) (qq ι) (G ι) y).im = 0)
    (hrealp : ∀ ι, (Lam (θp ι) (Qp ι) (μ ι) (αp ι) (qqp ι) (Gp ι) y).im = 0)
    (hΓ : ∀ ι, ComplexGammaProduct (μ ι) (y * I) ≠ 0) {ε₀ : ℝ}
    (hL : ‖(G none (y * I) * ∏ i, Gp (some i) (y * I)) / (Gp none (y * I) * ∏ i, G (some i) (y * I)) -
        Complex.exp (h (y * I))‖ ≤ ε₀)
    (hε : ε₀ * Real.exp ‖h (y * I)‖ ≤ 1 / 2) :
    ∃ j : ℤ, |(h (y * I) + (lp (α none) (qq none) (y * I) - lp (αp none) (qqp none) (y * I)) +
        ∑ i, (lp (αp (some i)) (qqp (some i)) (y * I) - lp (α (some i)) (qq (some i)) (y * I))).im +
      ((Real.log (Q none) - Real.log (Qp none)) + ∑ i, (Real.log (Qp (some i)) - Real.log (Q (some i)))) * y +
      (-(θ none - θp none) - ∑ i, (θp (some i) - θ (some i))) - j * Real.pi| ≤
      Real.pi * (ε₀ * Real.exp ‖h (y * I)‖) := by
  set R := (Lam (θ none) (Q none) (μ none) (α none) (qq none) (G none) y /
      Lam (θp none) (Qp none) (μ none) (αp none) (qqp none) (Gp none) y) *
    ∏ i, (Lam (θp (some i)) (Qp (some i)) (μ (some i)) (αp (some i)) (qqp (some i)) (Gp (some i)) y /
      Lam (θ (some i)) (Q (some i)) (μ (some i)) (α (some i)) (qq (some i)) (G (some i)) y) with hR
  have hRim : R.im = 0 :=
    im_zero_mul (im_zero_div (hreal none) (hrealp none))
      (im_zero_prod _ fun i => im_zero_div (hrealp (some i)) (hreal (some i)))
  set w0 := -((θ none - θp none) * I) + (y * I) * (Real.log (Q none) - Real.log (Qp none)) +
    lp (α none) (qq none) (y * I) - lp (αp none) (qqp none) (y * I) with hw0
  set wi := fun i : Fin r => -((θp (some i) - θ (some i)) * I) +
    (y * I) * (Real.log (Qp (some i)) - Real.log (Q (some i))) +
    lp (αp (some i)) (qqp (some i)) (y * I) - lp (α (some i)) (qq (some i)) (y * I) with hwi
  set L1 := G none (y * I) * ∏ i, Gp (some i) (y * I)
  set L2 := Gp none (y * I) * ∏ i, G (some i) (y * I)
  have hR2 : R = Complex.exp (w0 + ∑ i, wi i) * (L1 / L2) := by
    rw [hR, lam_ratio (hQ none) (hQp none) (μ none) (G none) (Gp none) y (hΓ none) (hqq none) (hα none) (hϑ none)
      (hqqp none) (hαp none) (hϑp none)]
    rw [Finset.prod_congr rfl fun i _ => lam_ratio (hQp (some i)) (hQ (some i)) (μ (some i)) (Gp (some i))
      (G (some i)) y (hΓ (some i)) (hqqp (some i)) (hαp (some i)) (hϑp (some i)) (hqq (some i)) (hα (some i))
      (hϑ (some i))]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.exp_add, Finset.prod_div_distrib]
    simp only [L1, L2]
    ring
  set hv := h (y * I)
  have hE : Complex.exp hv ≠ 0 := Complex.exp_ne_zero _
  set η := L1 / L2 / Complex.exp hv - 1 with hη
  have lieTransportOfStructure₃ : L1 / L2 = Complex.exp hv * (1 + η) := by rw [hη]; field_simp; ring
  have hηb : ‖η‖ ≤ ε₀ * Real.exp ‖hv‖ := by
    have : η = (L1 / L2 - Complex.exp hv) / Complex.exp hv := by rw [hη]; field_simp
    rw [this, norm_div]
    have h1 : Real.exp (-‖hv‖) ≤ ‖Complex.exp hv‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by have := Complex.abs_re_le_norm hv; rw [abs_le] at this; linarith)
    rw [div_le_iff₀ (norm_pos_iff.2 hE)]
    calc ‖L1 / L2 - Complex.exp hv‖ ≤ ε₀ := hL
      _ = ε₀ * Real.exp ‖hv‖ * Real.exp (-‖hv‖) := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ ε₀ * Real.exp ‖hv‖ * ‖Complex.exp hv‖ := by
          have hε0 : 0 ≤ ε₀ := (norm_nonneg _).trans hL
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hR3 : R = Complex.exp (w0 + ∑ i, wi i + hv) * (1 + η) := by
    rw [hR2, lieTransportOfStructure₃, Complex.exp_add (w0 + ∑ i, wi i) hv]; ring
  obtain ⟨j, hj⟩ := real_angle hRim hR3 (hηb.trans hε)
  refine ⟨j, le_trans (le_of_eq ?_) (hj.trans (mul_le_mul_of_nonneg_left hηb Real.pi_pos.le))⟩
  congr 1
  congr 1
  have hwi_im : (∑ i, wi i).im = ∑ i, (-(θp (some i) - θ (some i)) + y * (Real.log (Qp (some i)) - Real.log (Q (some i))) +
      (lp (αp (some i)) (qqp (some i)) (y * I) - lp (α (some i)) (qq (some i)) (y * I)).im) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hwi, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re]
    ring
  rw [show (w0 + ∑ i, wi i + hv).im = w0.im + (∑ i, wi i).im + hv.im by simp only [Complex.add_im], hwi_im]
  simp only [hw0, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.im_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end angle2

end ArtinGaloisProofs.TowerRankinSelbergBounds
