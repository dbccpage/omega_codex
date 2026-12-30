import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Mass
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
open ArtinGaloisProofs.ConfigMeasureFubini (tup finite_tup pool_finite box dens nu_eq theta_pos)
variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

lemma y_pos (c : Consts) : 0 < c.y := by
  unfold Consts.y; linarith [theta_pos c]

lemma theta_le_one (c : Consts) : c.ϑ ≤ 1 := by
  unfold Consts.ϑ
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((c.R : ℝ))]

lemma log_one_le {T : ℝ} (h : 9 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma X_one (ax : W.Ax c) (i : W.Fam) : 1 ≤ W.X i := one_le_pow₀ (by linarith [ax.T1 i])

lemma H4 (ax : W.Ax c) (i : W.Fam) : W.H c i ^ 4 = W.T i ^ (4 * c.C₁) := by
  rw [TowerWithFamilies.H, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [ax.T1 i])]
  norm_num [mul_comm]

def E (c : Consts) : ℝ := 4 * c.C₁ * (c.C + 1) + c.C + c.C₁ * c.C + 4 * c.C₁ * c.C + c.C₁ + 8

lemma E_ge (ax : W.Ax c) : 0 ≤ 4 * c.C₁ * (c.C + 1) ∧ 0 ≤ c.C₁ * c.C ∧ 0 ≤ c.C ∧ 0 ≤ c.C₁ := by
  obtain ⟨-, h1, h2, -⟩ := ax.A1
  exact ⟨by positivity, by positivity, by linarith, by linarith⟩

lemma base_le (ax : W.Ax c) {i : W.Fam} (hT : 9 ≤ W.T i) {π π' : B.Form} (p : W.Pool c i π) (p' : W.Pool c i π')
    {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 8 * W.H c i) : 1 ≤ B.cond π * B.cond π' * (1 + x) ∧
    B.cond π * B.cond π' * (1 + x) ≤ W.T i ^ (4 * c.C₁) := by
  have h1 := (ax.a4.rank π).2
  have h2 := (ax.a4.rank π').2
  have hH : 9 ≤ W.H c i := hT.trans (Real.self_le_rpow_of_one_le (by linarith) ax.A1.2.1)
  constructor
  · nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]
  · rw [← H4 ax]
    calc B.cond π * B.cond π' * (1 + x) ≤ W.H c i * W.H c i * (W.H c i * W.H c i) := by
          refine mul_le_mul (mul_le_mul p.2 p'.2 (by linarith) (by linarith)) ?_ (by linarith) (by positivity)
          nlinarith
      _ = _ := by ring

lemma inv_norm_entirePairL_imaginary_le (ax : W.Ax c) : ∃ K > (0 : ℝ), ∀ i, 9 ≤ W.T i → ∀ π π', W.Pool c i π → W.Pool c i π' →
    ∀ t : ℝ, |t| ≤ 8 * W.H c i → ‖W.DD π π' (t * I)‖⁻¹ ≤ K * W.T i ^ (4 * c.C₁ * c.C) := by
  obtain ⟨K, K0, h⟩ := ax.a4.brumleyBound₂
  refine ⟨K⁻¹, by positivity, fun i hT π π' p p' t ht => ?_⟩
  obtain ⟨b1, b2⟩ := base_le ax hT p p' (abs_nonneg t) ht
  have hl : K * W.T i ^ (-(4 * c.C₁ * c.C)) ≤ ‖W.DD π π' (t * I)‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ K0.le) (h π π' p.1 p'.1 t)
    calc W.T i ^ (-(4 * c.C₁ * c.C)) = (W.T i ^ (4 * c.C₁)) ^ (-c.C) := by
          rw [← Real.rpow_mul (by linarith)]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) b2 (by linarith [ax.A1.2.2.1])
  have hp : 0 < K * W.T i ^ (-(4 * c.C₁ * c.C)) := mul_pos K0 (Real.rpow_pos_of_pos (by linarith) _)
  refine (inv_anti₀ hp hl).trans_eq ?_
  rw [mul_inv, Real.rpow_neg (by linarith), inv_inv]

lemma norm_inv_pairL_le_rpow_of_re_eq_zero (ax : W.Ax c) : ∃ K > (0 : ℝ), ∀ i, 9 ≤ W.T i → ∀ π π', W.Pool c i π → W.Pool c i π' →
    ∀ z : ℂ, z.re = 0 → |z.im| ≤ 8 * W.H c i → ‖(W.DL π π' z)⁻¹‖ ≤ K * W.T i ^ (4 * c.C₁ * c.C) := by
  obtain ⟨K, K0, h⟩ := inv_norm_entirePairL_imaginary_le ax
  refine ⟨K, K0, fun i hT π π' p p' z hr him => ?_⟩
  have hz : (z.im : ℂ) * I = z := Complex.ext (by simp [hr]) (by simp)
  have hb := h i hT π π' p p' z.im him
  rw [hz] at hb
  refine le_trans ?_ hb
  unfold TowerWithFamilies.DL
  split_ifs
  · rw [norm_inv, norm_div, norm_mul, inv_div]
    rcases eq_or_ne z 0 with h0 | h0
    · simp [h0]
    have hle : ‖z‖ ≤ ‖z + 1‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      apply Real.sqrt_le_sqrt
      simp [Complex.normSq_apply, hr]
    rw [div_mul_eq_div_div_swap, ← one_div ‖W.DD π π' z‖]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  · rw [norm_inv]

lemma norm_pairL_le_rpow (ax : W.Ax c) : ∃ K > (0 : ℝ), ∀ i, 9 ≤ W.T i → ∀ π π', W.Pool c i π → W.Pool c i π' →
    ∀ z : ℂ, -c.ϑ ≤ z.re → ‖z‖ ≤ 8 * W.H c i → 2 * W.ι i ≤ |z.re| →
    ‖W.DL π π' z‖ ≤ K * W.T i ^ (4 * c.C₁ * (c.C + 1) + 1) := by
  obtain ⟨K, hK⟩ := ax.a4.b42 1 one_pos
  refine ⟨2 * (|K| + 1), by positivity, fun i hT π π' p p' z hr hn hι => ?_⟩
  obtain ⟨b1, b2⟩ := base_le ax hT p p' (norm_nonneg z) hn
  have hC := ax.A1.2.2.1
  have hm : max (-z.re) 0 ≤ 1 := max_le (by linarith [theta_le_one c]) zero_le_one
  have h1 : ‖W.DD π π' z‖ ≤ (|K| + 1) * W.T i ^ (4 * c.C₁ * (c.C + 1)) := by
    refine (hK π π' p.1 p'.1 z hr).trans (mul_le_mul (by linarith [le_abs_self K]) ?_ (by positivity) (by positivity))
    rw [Real.rpow_mul (by linarith : (0 : ℝ) ≤ W.T i) (4 * c.C₁)]
    calc (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (c.C * max (-z.re) 0 + 1)
        ≤ (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (c.C + 1) :=
          Real.rpow_le_rpow_of_exponent_le b1 (by nlinarith [le_max_right (-z.re) 0])
      _ ≤ _ := Real.rpow_le_rpow (by linarith) b2 (by linarith)
  rw [Real.rpow_add (by linarith : (0 : ℝ) < W.T i), Real.rpow_one]
  have h0 : 0 ≤ (|K| + 1) * W.T i ^ (4 * c.C₁ * (c.C + 1)) := by positivity
  unfold TowerWithFamilies.DL
  split_ifs
  · have hι0 : 0 < W.ι i := by
      unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
      linarith [one_div_pos.2 (lt_of_lt_of_le one_pos (log_one_le hT))]
    have hz : 2 * W.ι i ≤ ‖z‖ := hι.trans (Complex.abs_re_le_norm z)
    have hi : 1 ≤ W.T i * W.ι i := by
      have hl := log_one_le hT
      unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      linarith [Real.log_le_self (show 0 ≤ W.T i by linarith)]
    have h2 : ‖(z + 1) / z‖ ≤ 2 * W.T i := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      refine (norm_add_le z 1).trans ?_
      rw [norm_one]
      nlinarith [norm_nonneg z]
    rw [mul_div_assoc, norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) h0).trans_eq ?_
    ring
  · nlinarith

lemma omega_up (ax : W.Ax c) : ∃ K T₀ : ℝ, 0 < K ∧ ∀ i, T₀ ≤ W.T i → 9 ≤ W.T i → ∀ π, W.Pool c i π →
    ∀ σ t : ℝ, W.ι i ≤ σ → σ ≤ 2 * c.y → |t| ≤ 3 * W.H c i →
    ‖W.ω i π (σ + t * I) * W.χ c i (σ + t * I)‖ ≤
      K * W.T i ^ (1 + c.C + 2 + 4 * c.C₁ * c.C) * W.X i ^ (-(B.rank π : ℝ) * σ) := by
  obtain ⟨K1, K10, h1⟩ := inv_norm_entirePairL_imaginary_le ax
  obtain ⟨K2, T₀, K20, h2⟩ := ax.a5.ωbd 1 one_pos
  refine ⟨2 * (K1 * K2), T₀, by positivity, fun i hi hT π p σ t hσ hσ' ht => ?_⟩
  have hl := log_one_le hT
  have hι0 : 0 < W.ι i := by unfold TowerWithFamilies.ι TowerWithFamilies.𝓛; positivity
  have hH : 1 ≤ W.H c i := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  have hy : σ ≤ 1 / 10 := by
    have := theta_le_one c
    unfold Consts.y at hσ'; linarith
  have hχ : ‖W.χ c i (σ + t * I)‖ ≤ 2 := by
    refine (ArtinGaloisProofs.ConfigMeasureFubini.chi_bound ax i _ ?_).1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero]
    rw [abs_le]; constructor <;> linarith
  have hω := h2 i hi π p.1 (p.2.trans (by linarith)) (σ + t * I) (by simp; linarith) (by simp; linarith) (by simpa)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero,
    Real.rpow_one] at hω
  have hR : (W.Res π)⁻¹ ≤ K1 * W.T i ^ (4 * c.C₁ * c.C) := by
    have h := h1 i hT π π p p 0 (by simp; linarith)
    simpa [TowerWithFamilies.Res] using h
  have hR0 : 0 ≤ (W.Res π)⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hs : (σ ^ 2)⁻¹ ≤ W.T i ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) ((inv_anti₀ hι0 hσ).trans ?_) 2
    unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
    rw [one_div, inv_inv]
    exact Real.log_le_self (by linarith)
  have hT' : W.T i ^ (c.C * σ) ≤ W.T i ^ c.C :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_of_le_one_right (by linarith [ax.A1.2.2.1]) (by linarith))
  have hX : 0 ≤ W.X i ^ (-(B.rank π : ℝ) * σ) := Real.rpow_nonneg (by linarith [X_one ax i]) _
  rw [norm_mul]
  calc ‖W.ω i π (σ + t * I)‖ * ‖W.χ c i (σ + t * I)‖
      ≤ (K2 * W.T i * W.T i ^ c.C * W.X i ^ (-(B.rank π : ℝ) * σ) *
          ((K1 * W.T i ^ (4 * c.C₁ * c.C)) * W.T i ^ (2 : ℝ))) * 2 := by
        refine mul_le_mul ?_ hχ (norm_nonneg _) (by positivity)
        refine hω.trans ?_
        rw [div_eq_mul_inv, mul_inv]
        refine mul_le_mul ?_ (mul_le_mul hR hs (by positivity) (by positivity)) (by positivity) (by positivity)
        gcongr
    _ = _ := by
        simp only [Real.rpow_add (by linarith : (0 : ℝ) < W.T i), Real.rpow_one]
        ring

lemma factors (ax : W.Ax c) : ∃ K T₀ : ℝ, 1 ≤ K ∧ 9 ≤ T₀ ∧ ∀ i, T₀ ≤ W.T i →
    6 * W.H c i ≤ K * W.T i ^ E c ∧ ((pool_finite ax i).toFinset.card : ℝ) ≤ K * W.T i ^ E c ∧
    ∀ π, W.Pool c i π → ∀ σ t : ℝ, W.ι i ≤ σ → σ ≤ 2 * c.y → |t| ≤ 3 * W.H c i →
      ‖W.ω i π (σ + t * I) * W.χ c i (σ + t * I)‖ ≤ K * W.T i ^ E c * W.X i ^ (-(B.rank π : ℝ) * σ) ∧
      ∀ π', W.Pool c i π' → ∀ u : ℝ, |u| ≤ 3 * W.H c i →
        ‖W.pf 0 (π, σ + t * I) (π', σ + u * I)‖ ≤ (K * W.T i ^ E c) ^ 4 := by
  obtain ⟨K1, K10, h1⟩ := norm_inv_pairL_le_rpow_of_re_eq_zero ax
  obtain ⟨K2, K20, h2⟩ := norm_pairL_le_rpow ax
  obtain ⟨K3, T3, K30, h3⟩ := omega_up ax
  obtain ⟨K4, h4⟩ := ax.a4.count
  obtain ⟨e1, e2, e3, e4⟩ := E_ge ax
  refine ⟨6 + K1 + K2 + K3 + |K4|, max 9 T3, by linarith [abs_nonneg K4], le_max_left _ _, fun i hi => ?_⟩
  obtain ⟨hT, hT3⟩ := max_le_iff.1 hi
  set K := 6 + K1 + K2 + K3 + |K4| with hK
  have hK4 := abs_nonneg K4
  have up : ∀ {k e : ℝ}, 0 ≤ k → k ≤ K → e ≤ E c → k * W.T i ^ e ≤ K * W.T i ^ E c := fun hk hk' he =>
    mul_le_mul hk' (Real.rpow_le_rpow_of_exponent_le (by linarith) he) (by positivity) (by linarith)
  have e5 : 0 ≤ 4 * c.C₁ * c.C := by positivity
  refine ⟨up (by norm_num) (by linarith) (by unfold E; linarith), ?_, fun π p σ t hσ hσ' ht => ⟨?_, fun π' p' u hu => ?_⟩⟩
  · refine le_trans ?_ (up (e := c.C₁ * c.C) hK4 (by linarith) (by unfold E; linarith))
    obtain ⟨hf, hc⟩ := h4 (W.H c i) (ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i)
    rw [← Set.ncard_eq_toFinset_card _ (pool_finite ax i), Real.rpow_mul (by linarith)]
    exact hc.trans (mul_le_mul_of_nonneg_right (le_abs_self K4) (Real.rpow_nonneg (by linarith [ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i]) _))
  · refine (h3 i hT3 hT π p σ t hσ hσ' ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [X_one ax i]) _))
    exact up K30.le (by linarith) (by unfold E; linarith)
  · have hs : W.Pool c i (B.star π) := ⟨(ax.a4.star π).2.1.le.trans p.1, (ax.a4.star π).2.2.1.le.trans p.2⟩
    have hs' : W.Pool c i (B.star π') := ⟨(ax.a4.star π').2.1.le.trans p'.1, (ax.a4.star π').2.2.1.le.trans p'.2⟩
    have hι0 : 0 < W.ι i := by
      unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
      linarith [one_div_pos.2 (lt_of_lt_of_le one_pos (log_one_le hT))]
    have hy : σ ≤ c.ϑ / 10 := by unfold Consts.y at hσ'; linarith
    have hth := theta_le_one c
    have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    have nb : ∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 6 * W.H c i → ‖z‖ ≤ 8 * W.H c i := fun z a b =>
      (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
    have hup : ∀ a b, W.Pool c i a → W.Pool c i b → ∀ z : ℂ, (z.re = -(2 * σ) ∨ z.re = 2 * σ) →
        |z.im| ≤ 6 * W.H c i → ‖W.DL a b z‖ ≤ K * W.T i ^ E c := fun a b pa pb z hz him => by
      have habs : |z.re| = 2 * σ := by rcases hz with h | h <;> simp [h, abs_of_pos, show 0 < σ by linarith]
      refine (h2 i hT a b pa pb z ?_ (nb z (by linarith) him) (by linarith)).trans
        (up K20.le (by linarith) (by unfold E; linarith))
      rcases hz with h | h <;> linarith
    have hin : ∀ a b, W.Pool c i a → W.Pool c i b → ∀ z : ℂ, z.re = 0 →
        |z.im| ≤ 6 * W.H c i → ‖(W.DL a b z)⁻¹‖ ≤ K * W.T i ^ E c := fun a b pa pb z hz him =>
      (h1 i hT a b pa pb z hz (by linarith)).trans (up K10.le (by linarith) (by unfold E; linarith))
    unfold TowerWithFamilies.pf
    rw [norm_mul, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (mul_le_mul (hup _ _ hs p' _ ?_ ?_) (hup _ _ p hs' _ ?_ ?_) (norm_nonneg _) ?_)
      (hin _ _ p p' _ ?_ ?_) (norm_nonneg _) ?_) (hin _ _ p' p _ ?_ ?_) (norm_nonneg _) ?_).trans_eq (by ring)
    all_goals first
      | positivity
      | (simp only [zero_add, zero_sub, add_re, sub_re, neg_re, add_im, sub_im, neg_im, ofReal_re, ofReal_im, mul_re, mul_im,
          I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
         first
          | (rw [abs_le]; constructor <;> linarith)
          | (left; linarith)
          | (right; linarith)
          | linarith)

theorem mass : ArtinGalois.A6.Mass := by
  intro c
  refine ⟨E c * ((4 * c.R ^ 2 + 3 * c.R : ℕ) : ℝ), fun B W ax => ?_⟩
  obtain ⟨K, T₀, K1, hT₀, hF⟩ := factors ax
  refine ⟨(c.R + 1) * K ^ (4 * c.R ^ 2 + 3 * c.R), T₀, by positivity, fun i hi σ hσ hσ' Φ b r hΦ => ?_⟩
  obtain ⟨hbox, hcard, hf⟩ := hF i hi
  have hT : 9 ≤ W.T i := hT₀.trans hi
  set M := K * W.T i ^ E c with hM
  have hM1 : 1 ≤ M := by
    obtain ⟨e1, e2, e3, e4⟩ := E_ge ax
    have e5 : 0 ≤ 4 * c.C₁ * c.C := by positivity
    exact one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by linarith) (by unfold E; linarith))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hΦ [] (by simp)).1
  have hX := X_one ax i
  have hσ0 : 0 < σ := by
    refine lt_of_lt_of_le ?_ hσ
    unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
    linarith [one_div_pos.2 (lt_of_lt_of_le one_pos (log_one_le hT))]
  set P := W.X i ^ (-(r : ℝ) * σ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  have hM0 : 0 ≤ M := by linarith
  have hpt : ∀ k, ∀ π ∈ (finite_tup ax i k).toFinset, ∀ t ∈ box W c i k,
      ‖dens W c i σ π t * Φ (List.ofFn fun a => (π a, σ + t a * I))‖ ≤ (M ^ 4) ^ (k * k) * M ^ k * P * b := by
    intro k π hπ t ht
    rw [Set.Finite.mem_toFinset] at hπ
    have hta : ∀ a, |t a| ≤ 3 * W.H c i := fun a => by
      obtain ⟨x1, x2⟩ := ht a (Set.mem_univ a)
      exact abs_le.2 ⟨by linarith, x2⟩
    have hΦ' := hΦ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) (by
      intro ξ hξ
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hξ
      exact ⟨hπ.1 a, by simp, by simpa using hta a⟩)
    by_cases hr : r ≤ ∑ a, B.rank (π a)
    swap
    · rw [hΦ'.2 (by simpa [ArtinGalois.A6.rkL, List.map_ofFn, List.sum_ofFn] using lt_of_not_ge hr), mul_zero, norm_zero]
      positivity
    rw [norm_mul]
    refine mul_le_mul ?_ hΦ'.1 (norm_nonneg _) (by positivity)
    unfold dens
    rw [norm_mul, mul_assoc]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (g := fun _ => (M ^ 4) ^ k) (fun a _ => ?_)).trans_eq (by simp)
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (g := fun _ => M ^ 4) (fun b' _ => ?_)).trans_eq (by simp)
      split_ifs
      · exact (hf _ (hπ.1 a) σ _ hσ hσ' (hta a)).2 _ (hπ.1 b') _ (hta b')
      · rw [norm_one]; exact one_le_pow₀ hM1
    · rw [norm_prod]
      calc ∏ a, ‖W.ω i (π a) (σ + t a * I) * W.χ c i (σ + t a * I)‖
          ≤ ∏ a, M * W.X i ^ (-(B.rank (π a) : ℝ) * σ) :=
            Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => (hf _ (hπ.1 a) σ _ hσ hσ' (hta a)).1
        _ = M ^ k * W.X i ^ (-((∑ a, B.rank (π a) : ℕ) : ℝ) * σ) := by
            rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by linarith), Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
            congr 2
            push_cast
            simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
        _ ≤ M ^ k * P := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX ?_) (by positivity)
            have : (r : ℝ) ≤ ((∑ a, B.rank (π a) : ℕ) : ℝ) := by exact_mod_cast hr
            nlinarith
  rw [nu_eq ax]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (c.R + 1), ‖((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹ *
          ∑ π ∈ (finite_tup ax i k).toFinset, ∫ t in box W c i k,
            dens W c i σ π t * Φ (List.ofFn fun a => (π a, σ + t a * I))‖
      ≤ ∑ k ∈ Finset.range (c.R + 1), M ^ (4 * c.R ^ 2 + 3 * c.R) * P * b := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ c.R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h1 : ‖((k.factorial : ℂ) * (2 * Real.pi) ^ k)⁻¹‖ ≤ 1 := by
          rw [norm_inv, norm_mul, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            RCLike.norm_ofNat]
          exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
            (by exact_mod_cast k.factorial_pos) (one_le_pow₀ (by linarith [Real.pi_gt_three])))
        have hvol : volume.real (box W c i k) = (6 * W.H c i) ^ k := by
          have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
          rw [box, Measure.real, volume_pi_pi, ENNReal.toReal_prod]
          simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [ENNReal.toReal_ofReal (by linarith)]
          ring
        have hfin : volume (box W c i k) < ⊤ := (ArtinGaloisProofs.ConfigMeasureFubini.box_compact i k).measure_lt_top
        have h2 : ∀ π ∈ (finite_tup ax i k).toFinset,
            ‖∫ t in box W c i k, dens W c i σ π t * Φ (List.ofFn fun a => (π a, σ + t a * I))‖
              ≤ (M ^ 4) ^ (k * k) * M ^ k * P * b * M ^ k := fun π hπ => by
          refine (norm_setIntegral_le_of_norm_le_const hfin (hpt k π hπ)).trans ?_
          rw [hvol]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i]) hbox k) (by positivity)
        have h3 : (((finite_tup ax i k).toFinset.card : ℕ) : ℝ) ≤ M ^ k := by
          refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k)
          rw [← Nat.cast_pow]
          refine Nat.cast_le.2 ((Finset.card_le_card (t := Fintype.piFinset fun _ : Fin k => (pool_finite ax i).toFinset) ?_).trans_eq (by simp))
          intro π hπ
          simp only [Set.Finite.mem_toFinset] at hπ
          simpa [Fintype.mem_piFinset] using hπ.1
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans ?_))
        rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
        calc M ^ k * ((M ^ 4) ^ (k * k) * M ^ k * P * b * M ^ k)
            = M ^ (4 * k ^ 2 + 3 * k) * P * b := by rw [← pow_mul]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 ?_) hP0) hb
              gcongr
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hM, mul_pow, ← Real.rpow_natCast (W.T i ^ E c),
          ← Real.rpow_mul (by linarith)]
        push_cast
        ring

end ArtinGaloisProofs.A6Mass
