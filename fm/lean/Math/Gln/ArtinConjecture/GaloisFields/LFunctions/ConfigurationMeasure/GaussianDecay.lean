import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Move
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

lemma theta_le (_ax : W.Ax c) : c.ϑ ≤ 1 := by
  unfold Consts.ϑ
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (c.R : ℝ)]

lemma T_le_H (ax : W.Ax c) (i : W.Fam) : W.T i ≤ W.H c i :=
  Real.self_le_rpow_of_one_le (by linarith [ax.T1 i]) ax.A1.2.1

lemma L_pos (ax : W.Ax c) (i : W.Fam) : 0 < W.𝓛 i := Real.log_pos (by linarith [ax.T1 i])

lemma L_le (ax : W.Ax c) (i : W.Fam) : W.𝓛 i ≤ W.H c i := by
  have h := Real.log_le_sub_one_of_pos (show 0 < W.T i by linarith [ax.T1 i])
  have := T_le_H ax i
  change Real.log (W.T i) ≤ _
  linarith

lemma pool_star (ax : W.Ax c) {i : W.Fam} {π : B.Form} (h : W.Pool c i π) : W.Pool c i (B.star π) :=
  ⟨(ax.a4.star π).2.1.le.trans h.1, (ax.a4.star π).2.2.1.le.trans h.2⟩

lemma conds (ax : W.Ax c) {i : W.Fam} {π π' : B.Form} (h : W.Pool c i π) (h' : W.Pool c i π') {u : ℝ}
    (u0 : 0 ≤ u) (hu : u ≤ 7 * W.H c i) :
    1 ≤ B.cond π * B.cond π' * (1 + u) ∧ B.cond π * B.cond π' * (1 + u) ≤ 8 * W.H c i ^ 3 := by
  have h1 := (ax.a4.rank π).2
  have h2 := (ax.a4.rank π').2
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  constructor
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) (by linarith)
  · calc B.cond π * B.cond π' * (1 + u) ≤ W.H c i * W.H c i * (8 * W.H c i) :=
          mul_le_mul (mul_le_mul h.2 h'.2 (by linarith) (by linarith)) (by linarith) (by linarith) (by positivity)
      _ = _ := by ring

lemma rpow_le_npow {x X a : ℝ} {n : ℕ} (hx : 1 ≤ x) (hX : x ≤ X) (ha : a ≤ n) : x ^ a ≤ X ^ n :=
  (Real.rpow_le_rpow_of_exponent_le hx ha).trans (by rw [Real.rpow_natCast]; gcongr)

lemma up (ax : W.Ax c) : ∃ (Q : ℝ) (e : ℕ), 0 ≤ Q ∧ ∀ i π π', W.Pool c i π → W.Pool c i π' → ∀ z : ℂ,
    W.ι i ≤ |z.re| → |z.re| ≤ c.ϑ → |z.im| ≤ 6 * W.H c i → ‖W.DL π π' z‖ ≤ Q * W.H c i ^ e := by
  obtain ⟨K, hK⟩ := ax.a4.b42 1 one_pos
  refine ⟨max K 0 * 8 ^ ⌈c.C + 1⌉₊ * 2, 3 * ⌈c.C + 1⌉₊ + 1, by positivity, fun i π π' h h' z hl hr hi => ?_⟩
  have hθ := theta_le ax
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  have hL := L_pos ax i
  have hz : ‖z‖ ≤ 7 * W.H c i := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  obtain ⟨hb1, hb2⟩ := conds ax h h' (norm_nonneg z) hz
  have he : c.C * max (-z.re) 0 + 1 ≤ (⌈c.C + 1⌉₊ : ℕ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hm : max (-z.re) 0 ≤ 1 := max_le ((neg_le_abs _).trans (hr.trans hθ)) zero_le_one
    nlinarith [ax.A1.2.2.1, le_max_right (-z.re) 0]
  have hd : ‖W.DD π π' z‖ ≤ max K 0 * (8 * W.H c i ^ 3) ^ ⌈c.C + 1⌉₊ :=
    (hK π π' h.1 h'.1 z (by linarith [(abs_le.1 hr).1])).trans <|
      mul_le_mul (le_max_left _ _) (rpow_le_npow hb1 hb2 he) (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)
  have hι : 0 < W.ι i := one_div_pos.2 hL
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hι (hl.trans (Complex.abs_re_le_norm z))
  have hq : ‖(z + 1) / z‖ ≤ 2 * W.H c i := by
    rw [norm_div, div_le_iff₀ hz0]
    have h1 : ‖z + 1‖ ≤ ‖z‖ + 1 := (norm_add_le _ _).trans (by simp)
    have h2 : 1 ≤ W.H c i * ‖z‖ := by
      have h3 : W.𝓛 i * W.ι i = 1 := mul_one_div_cancel hL.ne'
      rw [← h3]
      exact mul_le_mul (L_le ax i) (hl.trans (Complex.abs_re_le_norm z)) hι.le (by linarith)
    nlinarith
  have : ‖W.DL π π' z‖ ≤ ‖W.DD π π' z‖ * (2 * W.H c i) := by
    unfold TowerWithFamilies.DL
    split_ifs with e
    · rw [mul_div_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    · exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
  refine this.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_)
  rw [mul_pow, ← pow_mul]
  ring

lemma low (ax : W.Ax c) : ∃ (Q : ℝ) (e : ℕ), 0 ≤ Q ∧ ∀ i π π', W.Pool c i π → W.Pool c i π' → ∀ t : ℝ,
    |t| ≤ 6 * W.H c i → ‖W.DD π π' (t * I)‖⁻¹ ≤ Q * W.H c i ^ e := by
  obtain ⟨K, hK, hb⟩ := ax.a4.brumleyBound₂
  refine ⟨K⁻¹ * 8 ^ ⌈c.C⌉₊, 3 * ⌈c.C⌉₊, by positivity, fun i π π' h h' t ht => ?_⟩
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  obtain ⟨hb1, hb2⟩ := conds ax h h' (abs_nonneg t) (by linarith)
  have h0 : 0 < K * (B.cond π * B.cond π' * (1 + |t|)) ^ (-c.C) := mul_pos hK (Real.rpow_pos_of_pos (by linarith) _)
  refine (inv_anti₀ h0 (hb π π' h.1 h'.1 t)).trans ?_
  rw [mul_inv, Real.rpow_neg (by linarith), inv_inv, pow_mul, mul_assoc K⁻¹ (8 ^ _), ← mul_pow]
  gcongr
  exact rpow_le_npow hb1 hb2 (Nat.le_ceil _)

lemma axis {Q : ℝ} {z : ℂ} {π π' : B.Form} (hz : z.re = 0) (h : ‖W.DD π π' z‖⁻¹ ≤ Q) (hQ : 0 ≤ Q) :
    ‖(W.DL π π' z)⁻¹‖ ≤ Q := by
  unfold TowerWithFamilies.DL
  split_ifs with e
  · rw [inv_div, mul_comm (W.DD π π' z), ← div_div, norm_div, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
    refine mul_le_of_le_one_left hQ ?_
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, hz]
  · rwa [norm_inv]

lemma exists_norm_weight_le_pow (ax : W.Ax c) : ∃ (Q : ℝ) (e : ℕ) (T₀ : ℝ), 0 ≤ Q ∧ ∀ i, T₀ ≤ W.T i → ∀ π, W.Pool c i π → ∀ s : ℂ,
    W.ι i ≤ s.re → s.re ≤ 2 * c.y → |s.im| ≤ 3 * W.H c i → ‖W.ω i π s‖ ≤ Q * W.H c i ^ e := by
  obtain ⟨K, T₀, hK, hb⟩ := ax.a5.ωbd 1 one_pos
  obtain ⟨Q, e, hQ, hl⟩ := low ax
  refine ⟨K * Q, ⌈c.C⌉₊ + e + 3, T₀, by positivity, fun i hi π h s h1 h2 h3 => ?_⟩
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  have hT := ax.T1 i
  have hTH := T_le_H ax i
  have hL := L_pos ax i
  have hs : 0 < s.re := (one_div_pos.2 hL).trans_le h1
  have hs1 : s.re ≤ 1 := by
    have := theta_le ax
    unfold Consts.y at h2
    linarith
  refine (hb i hi π h.1 (by linarith [h.2]) s hs h2 h3).trans ?_
  have e1 : W.T i ^ (c.C * s.re) ≤ W.H c i ^ ⌈c.C⌉₊ :=
    rpow_le_npow (by linarith) hTH ((mul_le_of_le_one_right (by linarith [ax.A1.2.2.1]) hs1).trans (Nat.le_ceil _))
  have e2 : W.X i ^ (-(B.rank π : ℝ) * s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by linarith))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hs.le)
  have e3 : (W.Res π)⁻¹ ≤ Q * W.H c i ^ e := by
    have := hl i π π h h 0 (by rw [abs_zero]; positivity)
    simpa [TowerWithFamilies.Res] using this
  have e4 : (s.re ^ 2)⁻¹ ≤ W.H c i ^ 2 := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hs.le) ?_ 2
    refine (inv_anti₀ (one_div_pos.2 hL) h1).trans ?_
    simpa using L_le ax i
  have hX : 0 ≤ W.X i ^ (-(B.rank π : ℝ) * s.re) :=
    Real.rpow_nonneg (pow_nonneg (by linarith) _) _
  have hR : 0 ≤ (W.Res π)⁻¹ := inv_nonneg.2 (norm_nonneg _)
  rw [div_eq_mul_inv, mul_inv]
  calc K * W.T i ^ (1 : ℝ) * W.T i ^ (c.C * s.re) * W.X i ^ (-(B.rank π : ℝ) * s.re) * ((W.Res π)⁻¹ * (s.re ^ 2)⁻¹)
      ≤ K * W.H c i * W.H c i ^ ⌈c.C⌉₊ * 1 * ((Q * W.H c i ^ e) * W.H c i ^ 2) := by
        rw [Real.rpow_one]
        gcongr
    _ = _ := by ring

lemma count (ax : W.Ax c) : ∃ (Q : ℝ) (e : ℕ), 0 ≤ Q ∧ ∀ i, ({π | W.Pool c i π}.ncard : ℝ) ≤ Q * W.H c i ^ e := by
  obtain ⟨K, hK⟩ := ax.a4.count
  refine ⟨max K 0, ⌈c.C⌉₊, le_max_right _ _, fun i => ?_⟩
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  exact ((hK _ hH).2).trans (mul_le_mul (le_max_left _ _) (rpow_le_npow hH le_rfl (Nat.le_ceil _))
    (Real.rpow_nonneg (by linarith) _) (le_max_right _ _))

lemma sizes (ax : W.Ax c) : ∃ (Q : ℝ) (e : ℕ) (T₀ : ℝ), 1 ≤ Q ∧ ∀ i, T₀ ≤ W.T i →
    (({π | W.Pool c i π}.ncard : ℝ) ≤ Q * W.H c i ^ e) ∧ ∀ π, W.Pool c i π →
      (∀ s : ℂ, W.ι i ≤ s.re → s.re ≤ 2 * c.y → |s.im| ≤ 3 * W.H c i → ‖W.ω i π s‖ ≤ Q * W.H c i ^ e) ∧
      ∀ π', W.Pool c i π' →
        (∀ z : ℂ, W.ι i ≤ |z.re| → |z.re| ≤ c.ϑ → |z.im| ≤ 6 * W.H c i → ‖W.DL π π' z‖ ≤ Q * W.H c i ^ e) ∧
        ∀ z : ℂ, z.re = 0 → |z.im| ≤ 6 * W.H c i → ‖(W.DL π π' z)⁻¹‖ ≤ Q * W.H c i ^ e := by
  obtain ⟨Q1, e1, q1, h1⟩ := up ax
  obtain ⟨Q2, e2, q2, h2⟩ := low ax
  obtain ⟨Q3, e3, T₀, q3, h3⟩ := exists_norm_weight_le_pow ax
  obtain ⟨Q4, e4, q4, h4⟩ := count ax
  refine ⟨Q1 + Q2 + Q3 + Q4 + 1, e1 + e2 + e3 + e4, T₀, by linarith, fun i hi => ?_⟩
  have hH := ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i
  have key : ∀ {x Q' : ℝ} {e' : ℕ}, x ≤ Q' * W.H c i ^ e' → 0 ≤ Q' → Q' ≤ Q1 + Q2 + Q3 + Q4 + 1 →
      e' ≤ e1 + e2 + e3 + e4 → x ≤ (Q1 + Q2 + Q3 + Q4 + 1) * W.H c i ^ (e1 + e2 + e3 + e4) := fun h _ hq he =>
    h.trans (mul_le_mul hq (pow_le_pow_right₀ hH he) (by positivity) (by linarith))
  refine ⟨key (h4 i) q4 (by linarith) (by omega), fun π hp => ⟨fun s a b d => key (h3 i hi π hp s a b d) q3 (by linarith)
    (by omega), fun π' hp' => ⟨fun z a b d => key (h1 i π π' hp hp' z a b d) q1 (by linarith) (by omega),
    fun z a b => key (e' := e2) (Q' := Q2) ?_ q2 (by linarith) (by omega)⟩⟩⟩
  refine axis a ?_ (by positivity)
  have hz : z = (z.im : ℂ) * I := Complex.ext (by simp [a]) (by simp)
  have := h2 i π π' hp hp' z.im b
  rwa [← hz] at this

lemma gauss (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : x ^ n * Real.exp (-x ^ 2 / 4) ≤ 4 ^ n * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := x ^ 2 / 4) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  calc x ^ n * Real.exp (-x ^ 2 / 4) ≤ (x ^ 2) ^ n * Real.exp (-x ^ 2 / 4) := by
        gcongr
        nlinarith
    _ ≤ Real.exp (x ^ 2 / 4) * (4 ^ n * n.factorial) * Real.exp (-x ^ 2 / 4) := by gcongr
    _ = _ := by rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp [neg_div]

end ArtinGaloisProofs.A6Move
