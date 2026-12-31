import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.SourceBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.IdlePieceBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma exists_env_of_large_T (h : W.Ax c) : ∃ T₀, ∀ i, T₀ ≤ W.T i → Env W c i := by
  obtain ⟨T₁, hb⟩ := h.a4.b43 c.C₁ 1 one_pos
  refine ⟨max (max T₁ 30) (Real.exp (max 2 (100 / c.y))), fun i hT => ?_⟩
  simp only [max_le_iff] at hT
  have hT0 : 0 < W.T i := by linarith [h.T1 i]
  have hL : max 2 (100 / c.y) ≤ W.𝓛 i := by
    rw [TowerWithFamilies.𝓛, ← Real.log_exp (max 2 (100 / c.y))]
    exact Real.log_le_log (Real.exp_pos _) hT.2
  simp only [max_le_iff] at hL
  have hι : W.ι i = W.𝓛 i ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; simp [TowerWithFamilies.ι]
  have mono : ∀ a b : ℝ, a ≤ b → W.𝓛 i ^ a ≤ W.𝓛 i ^ b := fun a b =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [hL.1])
  have hp : 0 < W.ι i := one_div_pos.2 (by linarith [hL.1])
  refine ⟨hL.1, hp, ?_, hι ▸ mono _ _ (by norm_num), hι ▸ mono _ _ (by norm_num), mono _ _ (by norm_num), hT.1.2,
    fun π hπ x hx => ?_⟩
  · have hy := y_pos (c := c)
    have h2 := hL.2
    rw [div_le_iff₀ hy] at h2
    rw [TowerWithFamilies.ι, div_le_div_iff₀ (by linarith [hL.1]) (by norm_num)]
    linarith
  · have hx' : W.𝓛 i ^ (-10 : ℝ) ≤ x := by
      refine le_trans (le_trans (mono _ (-2) (by norm_num)) ?_) hx
      rw [Real.rpow_neg (by linarith [hL.1]), Real.rpow_two, TowerWithFamilies.ι, div_div, ← one_div,
        div_le_div_iff₀ (by nlinarith [hL.1]) (by linarith [hL.1])]
      nlinarith [hL.1]
    refine ⟨h.a4.summ π hπ.1 x (by linarith), ?_⟩
    have := (hb (W.T i) hT.1.1 x hx').2 π hπ.1 hπ.2
    simpa [TowerWithFamilies.𝓛] using this

lemma H_one (h : W.Ax c) : 1 ≤ W.H c i :=
  Real.one_le_rpow (by linarith [h.T1 i]) (by linarith [h.A1.2.1])

lemma L_le (h : W.Ax c) : W.𝓛 i + 1 ≤ W.T i := by
  have := Real.log_le_sub_one_of_pos (show 0 < W.T i by linarith [h.T1 i])
  simp only [TowerWithFamilies.𝓛]; linarith

def CoupleDenominatorExponent (c : Consts) : ℝ := (3 * c.C₁ + 1) * (c.C + 1) + 1

lemma Cn_nonneg₂ (h : W.Ax c) : 0 ≤ CoupleDenominatorExponent c := by
  unfold CoupleDenominatorExponent; nlinarith [h.A1.2.1, h.A1.2.2.1]

lemma norm_DL_le_rpow_coupleDenominatorExponent (h : W.Ax c) : ∃ K, 1 ≤ K ∧ ∀ i, Env W c i → ∀ π π', W.Pool c i π → W.Pool c i π' → ∀ z : ℂ,
    W.ι i ≤ |z.re| → -c.ϑ ≤ z.re → |z.re| ≤ 1 → |z.im| ≤ 20 * W.H c i → ‖W.DL π π' z‖ ≤ K * W.T i ^ CoupleDenominatorExponent c := by
  obtain ⟨K, hK⟩ := h.a4.b42 1 one_pos
  refine ⟨max K 1, le_max_right _ _, fun i he π π' hp hp' z h1 h2 h3 h4 => ?_⟩
  have hT := he.hT
  have hC := h.A1.2.2.1
  have hC1 := h.A1.2.1
  have hH := H_one (i := i) h
  have h1T : 1 ≤ W.T i := by linarith
  have hz : ‖z‖ ≤ 21 * W.H c i := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have c1 := (h.a4.rank π).2
  have c2 := (h.a4.rank π').2
  have hbase : B.cond π * B.cond π' * (1 + ‖z‖) ≤ W.T i ^ (3 * c.C₁ + 1) := by
    calc B.cond π * B.cond π' * (1 + ‖z‖) ≤ W.H c i * W.H c i * (30 * W.H c i) :=
          mul_le_mul (mul_le_mul hp.2 hp'.2 (by linarith) (by linarith)) (by linarith) (by positivity) (by positivity)
      _ ≤ W.H c i * W.H c i * (W.T i * W.H c i) := by gcongr
      _ = _ := by
        rw [show 3 * c.C₁ + 1 = c.C₁ + c.C₁ + c.C₁ + 1 by ring, Real.rpow_add (by linarith), Real.rpow_add (by linarith),
          Real.rpow_add (by linarith), Real.rpow_one]
        simp only [TowerWithFamilies.H]; ring
  have hb1 : 1 ≤ B.cond π * B.cond π' * (1 + ‖z‖) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c1 c2) (by linarith [norm_nonneg z])
  have hD : ‖W.DD π π' z‖ ≤ max K 1 * W.T i ^ ((3 * c.C₁ + 1) * (c.C + 1)) := by
    refine (hK π π' hp.1 hp'.1 z h2).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_mul (by linarith)]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hb1 ?_) (Real.rpow_le_rpow (by linarith) hbase (by linarith))
    have : max (-z.re) 0 ≤ 1 := max_le (by linarith [neg_le_abs z.re]) zero_le_one
    nlinarith [le_max_right (-z.re) 0]
  rw [CoupleDenominatorExponent, Real.rpow_add (by linarith), Real.rpow_one, ← mul_assoc]
  unfold TowerWithFamilies.DL
  split_ifs with e
  · have hz0 : 0 < ‖z‖ := lt_of_lt_of_le he.hi (h1.trans (Complex.abs_re_le_norm z))
    rw [mul_div_assoc, norm_mul, norm_div]
    refine mul_le_mul hD ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ hz0]
    have h5 : 1 ≤ W.𝓛 i * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left (h1.trans (Complex.abs_re_le_norm z)) (by linarith [he.hL] : 0 ≤ W.𝓛 i)
      rwa [TowerWithFamilies.ι, mul_one_div, div_self (by linarith [he.hL])] at this
    calc ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
      _ ≤ _ := by nlinarith [L_le (i := i) h]
  · exact hD.trans (le_mul_of_one_le_right (by positivity) h1T)

lemma res_low (h : W.Ax c) : ∃ K, 0 < K ∧ ∀ i π, W.Pool c i π → 0 < W.Res π ∧ (W.Res π)⁻¹ ≤ K * W.T i ^ (2 * c.C₁ * c.C) := by
  obtain ⟨K, hK, hb⟩ := h.a4.brumleyBound₂
  refine ⟨K⁻¹, inv_pos.2 hK, fun i π hp => ?_⟩
  have hT : 0 < W.T i := by linarith [h.T1 i]
  have c1 := (h.a4.rank π).2
  have := hb π π hp.1 hp.1 0
  simp at this
  have h2 : K * W.T i ^ (-(2 * c.C₁ * c.C)) ≤ W.Res π := by
    refine le_trans ?_ this
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [show -(2 * c.C₁ * c.C) = (c.C₁ + c.C₁) * (-c.C) by ring, Real.rpow_mul hT.le, Real.rpow_add hT]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul hp.2 hp.2 (by linarith) (by positivity)) (by linarith [h.A1.2.2.1])
  have hpos : 0 < K * W.T i ^ (-(2 * c.C₁ * c.C)) := by positivity
  refine ⟨hpos.trans_le h2, (inv_anti₀ hpos h2).trans_eq ?_⟩
  rw [mul_inv, Real.rpow_neg hT.le, inv_inv]

lemma couple_low (h : W.Ax c) (hsym : A6.Symm) : ∃ T₀, ∀ i, T₀ ≤ W.T i → Env W c i → ∀ π π' z, Couple W c i π π' z → z.re < 0 →
    ‖(W.DD π' π (-z))⁻¹‖ ≤ W.T i / (-z.re) ∧ ‖(deriv (W.DD π π') z)⁻¹‖ ≤ W.T i := by
  obtain ⟨T₀, hb⟩ := h.a4.pairing_lower_bound (c.C₁ + 1) 1 one_pos
  refine ⟨T₀, fun i hT he π π' z hc hz => ?_⟩
  obtain ⟨-, hp, hp', h0, hzr, hzi⟩ := hc
  have hL : 1 ≤ W.𝓛 i := by linarith [he.hL]
  have hT0 : 0 < W.T i := by linarith [he.hT]
  have hy := y_pos (c := c); have hty := y_eq (c := c); have hth := theta_le (c := c)
  have hiy := he.hy; have h5 := he.h5; have h53 := he.h53
  have hH : W.H c i ≤ W.T i ^ (c.C₁ + 1) ∧ 7 * W.H c i ≤ W.T i ^ (c.C₁ + 1) := by
    rw [Real.rpow_add hT0, Real.rpow_one]
    have := H_one (i := i) h
    simp only [TowerWithFamilies.H] at this ⊢
    constructor <;> nlinarith [he.hT]
  have h2 : -Real.log (W.T i) ^ (-2 : ℝ) ≤ z.re := by
    have := Real.rpow_le_rpow_of_exponent_le hL (show (-5 : ℝ) ≤ -2 by norm_num)
    simp only [TowerWithFamilies.𝓛] at this hzr ⊢; linarith
  constructor
  · have hconj : W.DD π' π (conj z) = 0 := by
      rw [(hsym B c W h.a4 π π' hp.1 hp'.1 z (by linarith)).1, h0, map_zero]
    have hd := (hb (W.T i) hT π' π (by simp; exact ⟨⟨hp'.1, hp'.2.trans hH.1⟩, hp.1, hp.2.trans hH.1⟩) (-z)
      (by rw [Complex.neg_re, abs_neg, abs_of_neg hz]; exact le_trans (by linarith) h53) (by rw [Complex.neg_im, abs_neg]; linarith)
      (min 1 ‖-z - conj z‖) (Or.inl ⟨conj z, by rw [Complex.conj_im, abs_neg]; linarith, by simpa using h2, hconj, rfl⟩)).1
    have e : -z.re ≤ min 1 ‖-z - conj z‖ := by
      refine le_min (by linarith) (le_trans ?_ (Complex.abs_re_le_norm _))
      simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re]
      rw [abs_of_pos (by linarith)]; linarith
    have h3 : W.T i ^ (-1 : ℝ) * (-z.re) ≤ ‖W.DD π' π (-z)‖ := le_trans (mul_le_mul_of_nonneg_left e (by positivity)) hd
    rw [norm_inv]
    refine (inv_anti₀ (mul_pos (by positivity) (by linarith)) h3).trans_eq ?_
    rw [mul_inv, Real.rpow_neg_one, inv_inv, div_eq_mul_inv]
  · set f : ℂ → ℂ := W.DD π π'
    have hd : HasDerivAt f (deriv f z) z :=
      ((h.a4.hol π π' hp.1 hp'.1) z (show -c.ϑ ≤ z.re by linarith)).differentiableAt.hasDerivAt
    have hd0 : HasDerivAt (fun w : ℂ => f (z + w)) (deriv f z) ((0 : ℝ) : ℂ) := by
      simpa using HasDerivAt.comp_const_add z ((0 : ℝ) : ℂ) (by simpa using hd)
    have ht := hd0.comp_ofReal.tendsto_slope_zero_right
    have h3 : W.T i ^ (-1 : ℝ) ≤ ‖deriv f z‖ := by
      refine ge_of_tendsto ht.norm ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (-z.re) from lt_min one_pos (by linarith))] with r hr
      obtain ⟨r0, r1⟩ := hr
      rw [lt_min_iff] at r1
      have hd := (hb (W.T i) hT π π' (by simp; exact ⟨⟨hp.1, hp.2.trans hH.1⟩, hp'.1, hp'.2.trans hH.1⟩) (z + r)
        (by simp only [Complex.add_re, Complex.ofReal_re]; rw [abs_of_neg (by linarith)]; exact le_trans (by linarith) h53)
        (by simp; linarith) (min 1 ‖z + r - z‖) (Or.inl ⟨z, by linarith, h2, h0, rfl⟩)).1
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0, min_eq_right (by linarith)] at hd
      have h0' : f z = 0 := h0
      simp only [zero_add, Complex.ofReal_zero, add_zero, h0', sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos r0]
      rw [le_inv_mul_iff₀ r0]
      linarith
    rw [norm_inv]
    refine (inv_anti₀ (by positivity) h3).trans_eq ?_
    rw [Real.rpow_neg_one, inv_inv]

end ArtinGaloisProofs.IdlePieceBound
