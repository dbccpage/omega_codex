import Gln.ArtinConjecture.GaloisFields.LFunctions.ContourWeights.WeightBound
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.ContourWeightMass
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure ContourSizeConditions (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Prop where
  T9 : 9 ≤ W.T i
  L10 : 10 ≤ W.𝓛 i
  th : 5 * W.ι i ≤ c.ϑ
  y2 : W.ι i ≤ c.y

lemma theta_pos (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

lemma size (W : TowerWithFamilies B) (c : Consts) : ∃ T₀, ∀ i, T₀ ≤ W.T i → ContourSizeConditions W c i := by
  refine ⟨max 9 (Real.exp (max 10 (max (5 / c.ϑ) (1 / c.y)))), fun i hi => ?_⟩
  have h1 := (le_max_right _ _).trans hi
  have hL : max 10 (max (5 / c.ϑ) (1 / c.y)) ≤ W.𝓛 i := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  simp only [max_le_iff] at hL
  obtain ⟨h10, h5, hy⟩ := hL
  have := theta_pos c
  have hy0 : 0 < c.y := by unfold Consts.y; linarith
  refine ⟨(le_max_left _ _).trans hi, h10, ?_, ?_⟩
  · rw [div_le_iff₀ this] at h5
    rw [TowerWithFamilies.ι, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ hy0] at hy
    rw [TowerWithFamilies.ι, div_le_iff₀ (by linarith)]; linarith

namespace ContourSizeConditions
variable (s : ContourSizeConditions W c i)
include s
lemma T0 : 0 < W.T i := by linarith [s.T9]
lemma T1 : 1 ≤ W.T i := by linarith [s.T9]
lemma L0 : 0 < W.𝓛 i := by linarith [s.L10]
lemma rpow_iota_eq_exp_one : W.T i ^ W.ι i = Real.exp 1 := by
  have h : Real.log (W.T i) * (1 / Real.log (W.T i)) = 1 := mul_one_div_cancel s.L0.ne'
  rw [Real.rpow_def_of_pos s.T0, TowerWithFamilies.ι, TowerWithFamilies.𝓛, h]
lemma log_rpow_neg_natCast (n : ℕ) : W.𝓛 i ^ (-(n : ℝ)) = (W.𝓛 i ^ n)⁻¹ := by
  rw [Real.rpow_neg s.L0.le, Real.rpow_natCast]
lemma step {n m : ℕ} (h : n < m) : 2 * W.𝓛 i ^ (-(m : ℝ)) ≤ W.𝓛 i ^ (-(n : ℝ)) := by
  rw [s.log_rpow_neg_natCast, s.log_rpow_neg_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos s.L0 _), inv_mul_eq_div,
    le_div_iff₀ (pow_pos s.L0 _)]
  calc 2 * W.𝓛 i ^ n ≤ W.𝓛 i * W.𝓛 i ^ n := mul_le_mul_of_nonneg_right (by linarith [s.L10]) (pow_nonneg s.L0.le _)
    _ = W.𝓛 i ^ (n + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith [s.L10]) h
lemma iota_eq : W.ι i = W.𝓛 i ^ (-((1 : ℕ) : ℝ)) := by rw [s.log_rpow_neg_natCast, pow_one, TowerWithFamilies.ι, one_div]
lemma two : W.𝓛 i ^ (-2 : ℝ) ≤ W.ι i := by
  have h := s.step (show 1 < 2 by norm_num)
  have h0 : 0 < W.𝓛 i ^ (-2 : ℝ) := Real.rpow_pos_of_pos s.L0 _
  rw [← s.iota_eq, Nat.cast_ofNat] at h
  linarith
lemma geom : 0 < ee W i ∧ 2 * ee W i ≤ bb W i ∧ bb W i + ee W i ≤ W.ι i ∧ bb W i + ee W i ≤ qq W i ∧
    W.ι i ≤ 1 / 10 ∧ qq W i ≤ W.𝓛 i ^ (-2 : ℝ) := by
  have h5 := s.step (show 4 < 5 by norm_num)
  have h4 := s.step (show 3 < 4 by norm_num)
  have h1 := s.step (show 1 < 4 by norm_num)
  have h3 := s.step (show 2 < 3 by norm_num)
  rw [← s.iota_eq] at h1
  have e0 : 0 < ee W i := Real.rpow_pos_of_pos s.L0 _
  have q0 : 0 < qq W i := Real.rpow_pos_of_pos s.L0 _
  simp only [Nat.cast_ofNat] at h5 h4 h1 h3
  change 2 * ee W i ≤ bb W i at h5
  change 2 * bb W i ≤ qq W i at h4
  change 2 * bb W i ≤ W.ι i at h1
  change 2 * qq W i ≤ _ at h3
  refine ⟨e0, h5, by linarith, by linarith, ?_, by linarith⟩
  exact one_div_le_one_div_of_le (by norm_num) s.L10
lemma H1 (hC : 1 ≤ c.C₁) : W.T i ≤ W.H c i := Real.self_le_rpow_of_one_le s.T1 hC
lemma H4 : W.H c i ^ 4 = W.T i ^ (4 * c.C₁) := by
  rw [TowerWithFamilies.H, ← Real.rpow_natCast, ← Real.rpow_mul s.T0.le]; ring_nf
lemma rpow_succ_eq_height_mul : W.T i ^ (c.C₁ + 1) = W.H c i * W.T i := by
  rw [TowerWithFamilies.H, Real.rpow_add s.T0, Real.rpow_one]
lemma base (ax : W.Ax c) {π π' : B.Form} (p : W.Pool c i π) (p' : W.Pool c i π') {x : ℝ} (x0 : 0 ≤ x)
    (hx : x ≤ 8 * W.H c i) : 1 ≤ B.cond π * B.cond π' * (1 + x) ∧
    B.cond π * B.cond π' * (1 + x) ≤ W.T i ^ (4 * c.C₁) := by
  have h1 := (ax.a4.rank π).2
  have h2 := (ax.a4.rank π').2
  have hT := s.H1 ax.A1.2.1
  have hH : 9 ≤ W.H c i := s.T9.trans hT
  constructor
  · nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]
  · rw [← s.H4]
    calc B.cond π * B.cond π' * (1 + x) ≤ W.H c i * W.H c i * (W.H c i * W.H c i) := by
          refine mul_le_mul (mul_le_mul p.2 p'.2 (by linarith) (by linarith)) ?_ (by linarith) (by positivity)
          nlinarith
      _ = _ := by ring
lemma brumley_lower_bound_on_line (ax : W.Ax c) {K : ℝ} (K0 : 0 < K)
    (h : ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R → ∀ t : ℝ,
      K * (B.cond π * B.cond π' * (1 + |t|)) ^ (-c.C) ≤ ‖W.DD π π' (t * I)‖)
    {π π' : B.Form} (p : W.Pool c i π) (p' : W.Pool c i π') {t : ℝ} (ht : |t| ≤ 8 * W.H c i) :
    K * W.T i ^ (-(4 * c.C₁ * c.C)) ≤ ‖W.DD π π' (t * I)‖ := by
  obtain ⟨b1, b2⟩ := s.base ax p p' (abs_nonneg t) ht
  refine le_trans (mul_le_mul_of_nonneg_left ?_ K0.le) (h π π' p.1 p'.1 t)
  calc W.T i ^ (-(4 * c.C₁ * c.C)) = (W.T i ^ (4 * c.C₁)) ^ (-c.C) := by
        rw [← Real.rpow_mul s.T0.le]; ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) b2 (by linarith [ax.A1.2.2.1])
end ContourSizeConditions

lemma zero_neg (ax : W.Ax c) {π π' : B.Form} {w : ℂ} (p : W.Pool c i π) (p' : W.Pool c i π')
    (h : W.DD π π' w = 0) : w.re < 0 := by
  by_contra hn
  push Not at hn
  rcases hn.eq_or_lt with h0 | h0
  · obtain ⟨K, K0, hK⟩ := ax.a4.brumleyBound₂
    have := hK π π' p.1 p'.1 w.im
    have e : ((w.im : ℂ) * I) = w := by apply Complex.ext <;> simp [← h0]
    rw [e, h, norm_zero] at this
    have h1 := (ax.a4.rank π).2
    have h2 := (ax.a4.rank π').2
    have : 0 < B.cond π * B.cond π' * (1 + |w.im|) := by positivity
    nlinarith [Real.rpow_pos_of_pos this (-c.C)]
  · have := ax.a4.eq π π' p.1 p'.1 w h0
    have hne : W.DL π π' w ≠ 0 := by rw [this]; exact Complex.exp_ne_zero _
    simp [TowerWithFamilies.DL, h] at hne

lemma isZeroInRegion_swap_conj (hs : Symm) (ax : W.Ax c) (s : ContourSizeConditions W c i) {π π' : B.Form} {w : ℂ} (p : W.Pool c i π)
    (p' : W.Pool c i π') (h : IsZeroInRegion W c i π π' w) : IsZeroInRegion W c i π' π (conj w) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
  have := (hs B c W ax.a4 π π' p.1 p'.1 w (by linarith [h.2.1, s.two, s.th, theta_pos c])).1
  rw [this, h.2.2, map_zero]

set_option maxHeartbeats 800000 in
theorem exists_sizeConditions_and_bound_rpow (hs : Symm) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (ax : W.Ax c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K T₀ : ℝ, 0 < K ∧ ∀ i, T₀ ≤ W.T i → ContourSizeConditions W c i ∧ Gd W c i (K * W.T i ^ δ) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ δ = d + d := ⟨δ / 2, by linarith, by ring⟩
  obtain ⟨K1, T1, K10, h1⟩ := ax.a5.ωbd d hd
  have C1 : 0 < c.C₁ := by linarith [ax.A1.2.1]
  obtain ⟨K2, h2⟩ := ax.a4.b42 (d / (4 * c.C₁)) (by positivity)
  obtain ⟨T2, h3⟩ := ax.a4.zero_repulsion (c.C₁ + 2)
  obtain ⟨T3, h4⟩ := ax.a4.pairing_lower_bound (c.C₁ + 1) d hd
  obtain ⟨T4, h5⟩ := size W c
  obtain ⟨Kl, Kl1, hKl⟩ : ∃ Kl : ℝ, 1 ≤ Kl ∧ ∀ i, ContourSizeConditions W c i → W.𝓛 i ^ 5 ≤ Kl * W.T i ^ d := by
    refine ⟨max 1 ((5 / d) ^ 5), le_max_left _ _, fun i s => ?_⟩
    have h := Real.log_le_rpow_div s.T0.le (show 0 < d / 5 by positivity)
    refine (pow_le_pow_left₀ s.L0.le h 5).trans ?_
    rw [div_pow, ← Real.rpow_natCast (W.T i ^ (d / 5)), ← Real.rpow_mul s.T0.le, Nat.cast_ofNat,
      div_mul_cancel₀ d (by norm_num : (5 : ℝ) ≠ 0)]
    calc _ = (5 / d) ^ 5 * W.T i ^ d := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg s.T0.le _)
  let A := 2 * K1 * Real.exp (2 * c.C) * Kl
  let A' := max K2 0 * Real.exp (20 * c.C₁ * c.C) * (2 * Kl)
  have A0 : 0 ≤ A := by positivity
  have A0' : 0 ≤ A' := by positivity
  refine ⟨3 + Kl + A + A', max T1 (max T2 (max T3 T4)), by positivity, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨i1, i2, i3, i4⟩ := hi
  have s := h5 i i4
  refine ⟨s, ?_⟩
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := s.geom
  set Q := (3 + Kl + A + A') * W.T i ^ (d + d) with hQ
  have Td : 1 ≤ W.T i ^ d := Real.one_le_rpow s.T1 hd.le
  have Tdd : W.T i ^ d ≤ W.T i ^ (d + d) := Real.rpow_le_rpow_of_exponent_le s.T1 (by linarith)
  have Tdd' : W.T i ^ (d + d) = W.T i ^ d * W.T i ^ d := Real.rpow_add s.T0 _ _
  have hL : W.𝓛 i ^ 5 ≤ Q := (hKl i s).trans (mul_le_mul (by linarith) Tdd (by linarith) (by positivity))
  have hdQ : W.T i ^ d ≤ Q := Tdd.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hH : 9 ≤ W.H c i := s.T9.trans (s.H1 ax.A1.2.1)
  have norms_le_uniformBound : 7 * W.H c i + 1 ≤ W.T i ^ (c.C₁ + 1) := by rw [s.rpow_succ_eq_height_mul]; nlinarith [s.T9]
  have th := theta_pos c
  have cond : ∀ π, W.Pool c i π → B.rank π ≤ c.R ∧ B.cond π ≤ W.T i ^ (c.C₁ + 1) :=
    fun π p => ⟨p.1, p.2.trans (by linarith)⟩
  have cond2 : ∀ π, W.Pool c i π → B.rank π ≤ c.R ∧ B.cond π ≤ W.T i ^ (c.C₁ + 2) := fun π p =>
    ⟨p.1, (cond π p).2.trans (Real.rpow_le_rpow_of_exponent_le s.T1 (by linarith))⟩
  have hTE2 : W.T i ^ (c.C₁ + 1) + 1 ≤ W.T i ^ (c.C₁ + 2) := by
    rw [show c.C₁ + 2 = (c.C₁ + 1) + 1 by ring, Real.rpow_add s.T0 (c.C₁ + 1), Real.rpow_one]
    nlinarith [s.T9]
  have hm : ∀ x y : ℝ, W.T i ^ (-d) * x ≤ y → 0 ≤ y → x ≤ Q * y := fun x y h y0 => by
    rw [Real.rpow_neg s.T0.le, inv_mul_le_iff₀ (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hdQ y0)
  refine
    { hQ := ?_, e0 := g0, eb := g1, ba := g2, bq := g3, a1 := g4, e1 := ?_, H1 := by linarith,
      ss := fun π => (ax.a4.star π).1, star := ?_, up := ?_, om := ?_, low0 := ?_, low1 := ?_,
      uniq := ?_, flip := fun π π' w p p' h => isZeroInRegion_swap_conj hs ax s p p' h,
      neg := fun π π' w p p' h => zero_neg ax p p' h.2.2, coupleIsZeroInRegion := ?_, big := norms_le_uniformBound, diff := ?_ }
  · exact (by linarith : (3 : ℝ) ≤ 3 + Kl + A + A').trans (le_mul_of_one_le_right (by positivity) (Td.trans Tdd))
  · have : ee W i = (W.𝓛 i ^ 5)⁻¹ := by simpa [ee] using s.log_rpow_neg_natCast 5
    rw [this, ← div_eq_mul_inv, le_div_iff₀ (pow_pos s.L0 _), one_mul]
    exact hL
  · intro π p
    obtain ⟨-, r, q, -⟩ := ax.a4.star π
    exact ⟨by rw [r]; exact p.1, by rw [q]; exact p.2⟩
  · intro π π' p p' u u1 u2 u3
    have hu : ‖u‖ ≤ 8 * W.H c i := by linarith [Complex.norm_le_abs_re_add_abs_im u]
    obtain ⟨b1, b2⟩ := s.base ax p p' (norm_nonneg u) hu
    have hre : -c.ϑ ≤ u.re := by linarith [neg_abs_le u.re, s.th]
    have e1 : c.C * max (-u.re) 0 ≤ c.C * (5 * W.ι i) :=
      mul_le_mul_of_nonneg_left (max_le ((neg_le_abs _).trans u2) (by linarith [abs_nonneg u.re]))
        (by linarith [ax.A1.2.2.1])
    have e0 : 0 ≤ c.C * max (-u.re) 0 + d / (4 * c.C₁) := by
      have := ax.A1.2.2.1; positivity
    have hD : ‖W.DD π π' u‖ ≤ max K2 0 * Real.exp (20 * c.C₁ * c.C) * W.T i ^ d := by
      refine (h2 π π' p.1 p'.1 u hre).trans ?_
      rw [mul_assoc (max K2 0)]
      refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)
      refine (Real.rpow_le_rpow (by linarith) b2 e0).trans ?_
      rw [← Real.rpow_mul s.T0.le]
      refine (Real.rpow_le_rpow_of_exponent_le s.T1
        (show _ ≤ W.ι i * (20 * c.C₁ * c.C) + d from ?_)).trans_eq ?_
      · have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 4 * c.C₁ by linarith)
        rw [mul_add, mul_div_cancel₀ _ (by linarith : 4 * c.C₁ ≠ 0)]
        linarith
      · rw [Real.rpow_add s.T0, Real.rpow_mul s.T0.le, s.rpow_iota_eq_exp_one, Real.exp_one_rpow]
    have hf : ‖W.DL π π' u‖ ≤ ‖W.DD π π' u‖ * (2 * W.𝓛 i ^ 5) := by
      have hL5 : W.𝓛 i ≤ W.𝓛 i ^ 5 := le_self_pow₀ (by linarith [s.L10]) (by norm_num)
      have := s.L10
      unfold TowerWithFamilies.DL
      split_ifs with he
      · rw [mul_div_assoc, norm_mul, norm_div]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hun : W.ι i ≤ ‖u‖ := u1.trans (Complex.abs_re_le_norm u)
        have hu0 : 0 < ‖u‖ := lt_of_lt_of_le (by unfold TowerWithFamilies.ι; positivity) hun
        rw [div_le_iff₀ hu0]
        have hn : ‖u + 1‖ ≤ ‖u‖ + 1 := by simpa using norm_add_le u 1
        rw [TowerWithFamilies.ι, div_le_iff₀ s.L0] at hun
        nlinarith
      · exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
    refine hf.trans ((mul_le_mul hD (mul_le_mul_of_nonneg_left (hKl i s) (by norm_num)) (by linarith [pow_pos s.L0 5]) (by positivity)).trans ?_)
    calc _ = A' * W.T i ^ (d + d) := by rw [Tdd']; ring
      _ ≤ Q := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · intro π p z z1 z2 z3
    have i0 : 0 < W.ι i := by have := s.L0; unfold TowerWithFamilies.ι; positivity
    have z0 : 0 < z.re := by linarith
    have zy : z.re ≤ 2 * c.y := by linarith [s.y2]
    have hω := h1 i i1 π p.1 (p.2.trans (by linarith)) z z0 zy z3
    have hχ := ((hnu B c W ax i).2.2.1 z (by rw [abs_of_pos z0]; linarith)).1
    rw [norm_mul]
    refine (mul_le_mul hω hχ (norm_nonneg _) ((norm_nonneg _).trans hω)).trans ?_
    have e1 : W.T i ^ (c.C * z.re) ≤ Real.exp (2 * c.C) := by
      refine (Real.rpow_le_rpow_of_exponent_le s.T1
        (show c.C * z.re ≤ W.ι i * (2 * c.C) by
          linarith [mul_le_mul_of_nonneg_left z2 (show 0 ≤ c.C by linarith [ax.A1.2.2.1])])).trans_eq ?_
      rw [Real.rpow_mul s.T0.le, s.rpow_iota_eq_exp_one, Real.exp_one_rpow]
    have hX : 1 ≤ W.X i := one_le_pow₀ s.T1
    have e2 : W.X i ^ (-(B.rank π : ℝ) * z.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) z0.le)
    have e3 : (z.re ^ 2)⁻¹ ≤ Kl * W.T i ^ d := by
      refine le_trans ?_ (hKl i s)
      have : (W.𝓛 i)⁻¹ ≤ z.re := by simpa [TowerWithFamilies.ι] using z1
      calc (z.re ^ 2)⁻¹ ≤ ((W.𝓛 i)⁻¹ ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos (inv_pos.2 s.L0) 2) (pow_le_pow_left₀ (inv_nonneg.2 s.L0.le) this 2)
        _ = W.𝓛 i ^ 2 := by rw [inv_pow, inv_inv]
        _ ≤ _ := pow_le_pow_right₀ (by linarith [s.L10]) (by norm_num)
    have := s.T0
    have hX0 : (0 : ℝ) ≤ W.X i ^ (-(B.rank π : ℝ) * z.re) := Real.rpow_nonneg (by linarith) _
    have hR : 0 ≤ W.Res π := norm_nonneg _
    calc K1 * W.T i ^ d * W.T i ^ (c.C * z.re) * W.X i ^ (-(B.rank π : ℝ) * z.re) / (W.Res π * z.re ^ 2) * 2
        = K1 * W.T i ^ d * W.T i ^ (c.C * z.re) * W.X i ^ (-(B.rank π : ℝ) * z.re) * (z.re ^ 2)⁻¹ * 2 / W.Res π := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ K1 * W.T i ^ d * Real.exp (2 * c.C) * 1 * (Kl * W.T i ^ d) * 2 / W.Res π := by
          refine div_le_div_of_nonneg_right ?_ hR
          gcongr
      _ = A * W.T i ^ (d + d) / W.Res π := by rw [Tdd']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hR
  · intro π π' p p' hz u hr hi'
    have := (h4 (W.T i) i3 π π' (by simp [cond π p, cond π' p']) u hr (by linarith) 1
      (Or.inr ⟨rfl, fun z a b e => hz z ⟨a, b, e⟩⟩)).1
    exact hm _ _ this (norm_nonneg _)
  · intro π π' p p' w hw u hr hi'
    have := (h4 (W.T i) i3 π π' (by simp [cond π p, cond π' p']) u hr hi' _
      (Or.inl ⟨w, hw.1, hw.2.1, hw.2.2, rfl⟩)).1
    exact hm _ _ this (norm_nonneg _)
  · intro π π₁ π₂ z₁ z₂ p p₁ p₂ a b
    have h := h3 (W.T i) i2 π π₁ π₂ z₁ z₂ (by simp [cond2 π p, cond2 π₁ p₁, cond2 π₂ p₂])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨⟨a.1.trans hTE2, a.2.1⟩, b.1.trans hTE2, b.2.1⟩) a.2.2 b.2.2
    exact ⟨h.1, h.2.1⟩
  · intro π π' w hc
    obtain ⟨-, -, -, e, r, im⟩ := hc
    refine ⟨by linarith, le_trans ?_ r, e⟩
    change -_ ≤ -ee W i
    linarith
  · intro π π' w hc
    obtain ⟨-, p, p', -, r, -⟩ := hc
    change -ee W i ≤ _ at r
    refine (ax.a4.hol π π' p.1 p'.1 w ?_).differentiableAt
    simp only [Set.mem_ofPred_eq]
    linarith [s.th, g4]

end ArtinGaloisProofs.ContourWeightMass
