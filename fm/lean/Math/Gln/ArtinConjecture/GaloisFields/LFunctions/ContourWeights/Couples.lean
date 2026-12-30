import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MassAndRank
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.ContourWeightMass
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def bb : ℝ := W.𝓛 i ^ (-4 : ℝ)
def ee : ℝ := W.𝓛 i ^ (-5 : ℝ)
def qq : ℝ := W.𝓛 i ^ (-3 : ℝ)
def IsZeroInRegion (π π' : B.Form) (w : ℂ) : Prop :=
  |w.im| ≤ W.T i ^ (c.C₁ + 1) + 1 ∧ -W.𝓛 i ^ (-2 : ℝ) ≤ w.re ∧ W.DD π π' w = 0

structure Gd (Q : ℝ) : Prop where
  hQ : 3 ≤ Q
  e0 : 0 < ee W i
  eb : 2 * ee W i ≤ bb W i
  ba : bb W i + ee W i ≤ W.ι i
  bq : bb W i + ee W i ≤ qq W i
  a1 : W.ι i ≤ 1 / 10
  e1 : 1 ≤ Q * ee W i
  H1 : 1 ≤ W.H c i
  ss : ∀ π, B.star (B.star π) = π
  star : ∀ π, W.Pool c i π → W.Pool c i (B.star π)
  up : ∀ π π', W.Pool c i π → W.Pool c i π' → ∀ u : ℂ, W.ι i ≤ |u.re| → |u.re| ≤ 5 * W.ι i →
    |u.im| ≤ 7 * W.H c i → ‖W.DL π π' u‖ ≤ Q
  om : ∀ π, W.Pool c i π → ∀ s : ℂ, W.ι i ≤ s.re → s.re ≤ 2 * W.ι i → |s.im| ≤ 3 * W.H c i →
    ‖W.ω i π s * W.χ c i s‖ ≤ Q / W.Res π
  low0 : ∀ π π', W.Pool c i π → W.Pool c i π' → (∀ w, ¬IsZeroInRegion W c i π π' w) → ∀ u : ℂ,
    |u.re| ≤ qq W i → |u.im| ≤ 7 * W.H c i → 1 ≤ Q * ‖W.DD π π' u‖
  low1 : ∀ π π', W.Pool c i π → W.Pool c i π' → ∀ w, IsZeroInRegion W c i π π' w → ∀ u : ℂ,
    |u.re| ≤ qq W i → |u.im| ≤ W.T i ^ (c.C₁ + 1) → min 1 ‖u - w‖ ≤ Q * ‖W.DD π π' u‖
  uniq : ∀ π π₁ π₂ z₁ z₂, W.Pool c i π → W.Pool c i π₁ → W.Pool c i π₂ → IsZeroInRegion W c i π π₁ z₁ →
    IsZeroInRegion W c i π π₂ z₂ → π₁ = π₂ ∧ z₁ = z₂
  flip : ∀ π π' w, W.Pool c i π → W.Pool c i π' → IsZeroInRegion W c i π π' w → IsZeroInRegion W c i π' π (conj w)
  neg : ∀ π π' w, W.Pool c i π → W.Pool c i π' → IsZeroInRegion W c i π π' w → w.re < 0
  coupleIsZeroInRegion : ∀ π π' w, Couple W c i π π' w → IsZeroInRegion W c i π π' w
  big : 7 * W.H c i + 1 ≤ W.T i ^ (c.C₁ + 1)
  diff : ∀ π π' w, Couple W c i π π' w → DifferentiableAt ℂ (W.DD π π') w

variable {W c i}
variable {Q : ℝ}

lemma Gd.Q1 (g : Gd W c i Q) : 1 ≤ Q := by linarith [g.hQ]
lemma Gd.Q0 (g : Gd W c i Q) : 0 < Q := by linarith [g.hQ]
lemma Gd.pw (g : Gd W c i Q) {m n : ℕ} (h : m ≤ n) : Q ^ m ≤ Q ^ n := pow_le_pow_right₀ g.Q1 h

lemma inv_le (g : Gd W c i Q) {d : ℂ} {m : ℝ} (hm : 0 < m) (h : m ≤ Q * ‖d‖) : ‖d⁻¹‖ ≤ Q / m := by
  have h0 : 0 < ‖d‖ := by
    rcases (norm_nonneg d).eq_or_lt with h1 | h1
    · rw [← h1, mul_zero] at h; linarith
    · exact h1
  rw [norm_inv, inv_le_iff_one_le_mul₀ h0, div_mul_eq_mul_div, le_div_iff₀ hm, one_mul]
  exact h

lemma DL_eq_DD_of_ne {π π' : B.Form} (h : π ≠ π') (u : ℂ) : W.DL π π' u = W.DD π π' u := by
  simp [TowerWithFamilies.DL, h]

lemma inv_DL_self (π : B.Form) (u : ℂ) : (W.DL π π u)⁻¹ = (W.DD π π u)⁻¹ * (u / (u + 1)) := by
  simp only [TowerWithFamilies.DL, if_true, inv_div]
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

lemma ratio3 {u : ℂ} (h : |u.re| ≤ 1 / 2) : ‖u / (u + 1)‖ ≤ 3 := by
  have h1 : 1 / 2 ≤ ‖u + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp; linarith [(abs_le.1 h).1]
  rw [norm_div, div_le_iff₀ (by linarith)]
  have : ‖u‖ ≤ ‖u + 1‖ + 1 := by simpa using norm_sub_le (u + 1) 1
  linarith

lemma ratio0 {u : ℂ} (h : u.re = 0) : ‖u / (u + 1)‖ ≤ min 1 ‖u‖ := by
  have h1 : 1 ≤ ‖u + 1‖ := by simpa [h] using Complex.re_le_norm (u + 1)
  rw [norm_div]
  refine le_min ((div_le_one (by linarith)).2 ?_) (div_le_self (norm_nonneg _) h1)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, h]

lemma norm_imag_le {u v : ℂ} (h : u.re = 0) (h1 : u.im = v.im) : ‖u‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, h, h1]; nlinarith [sq_nonneg v.re]

lemma free (g : Gd W c i Q) {π π' : B.Form} (p : W.Pool c i π) (p' : W.Pool c i π') (ne : π ≠ π')
    (hz : ∀ w, ¬IsZeroInRegion W c i π π' w) {u : ℂ} (hr : |u.re| ≤ qq W i) (hi : |u.im| ≤ 7 * W.H c i) :
    ‖(W.DL π π' u)⁻¹‖ ≤ Q := by
  rw [DL_eq_DD_of_ne ne]
  simpa using inv_le g one_pos (g.low0 π π' p p' hz u hr hi)

lemma far (g : Gd W c i Q) {π π' : B.Form} (p : W.Pool c i π) (p' : W.Pool c i π') (ne : π ≠ π')
    {u : ℂ} (hr : |u.re| ≤ qq W i) (hi : |u.im| ≤ 7 * W.H c i)
    (hz : ∀ w, IsZeroInRegion W c i π π' w → ee W i ≤ ‖u - w‖) : ‖(W.DL π π' u)⁻¹‖ ≤ Q ^ 2 := by
  by_cases h : ∀ w, ¬IsZeroInRegion W c i π π' w
  · exact (free g p p' ne h hr hi).trans (le_self_pow₀ g.Q1 (by norm_num))
  · push Not at h
    obtain ⟨w, hw⟩ := h
    rw [DL_eq_DD_of_ne ne]
    have he : ee W i ≤ 1 := by linarith [g.ba, g.a1, g.e0, g.eb]
    have hm : ee W i ≤ min 1 ‖u - w‖ := le_min he (hz w hw)
    refine (inv_le g g.e0 (hm.trans (g.low1 π π' p p' w hw u hr (by linarith [g.big])))).trans ?_
    rw [div_le_iff₀ g.e0, sq]
    calc Q = Q * 1 := (mul_one Q).symm
      _ ≤ Q * (Q * ee W i) := mul_le_mul_of_nonneg_left g.e1 g.Q0.le
      _ = _ := by ring

lemma diag (g : Gd W c i Q) {π : B.Form} (p : W.Pool c i π) (hz : ∀ w, ¬IsZeroInRegion W c i π π w) {u : ℂ}
    (hr : |u.re| ≤ qq W i) (hi : |u.im| ≤ 7 * W.H c i) :
    ‖(W.DL π π u)⁻¹‖ ≤ Q * ‖u / (u + 1)‖ := by
  rw [inv_DL_self, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using inv_le g one_pos (g.low0 π π p p hz u hr hi)) (norm_nonneg _)

lemma norm_inv_pairL_diag_le_of_re_eq_zero (g : Gd W c i Q) {π : B.Form} (p : W.Pool c i π) {u : ℂ}
    (hr : u.re = 0) (hi : |u.im| ≤ 7 * W.H c i) : ‖(W.DL π π u)⁻¹‖ ≤ Q := by
  have hr' : |u.re| ≤ qq W i := by rw [hr, abs_zero]; linarith [g.bq, g.e0, g.eb]
  by_cases h : ∀ w, ¬IsZeroInRegion W c i π π w
  · refine (diag g p h hr' hi).trans ?_
    exact mul_le_of_le_one_right g.Q0.le ((ratio0 hr).trans (min_le_left _ _))
  · push Not at h
    obtain ⟨w, hw⟩ := h
    have hwr : w.im = 0 := by
      have := congrArg Complex.im (g.uniq π π π w (conj w) p p p hw (g.flip π π w p p hw)).2
      simp at this; linarith
    by_cases hu : u = 0
    · simp [hu, TowerWithFamilies.DL, g.Q0.le]
    have hm : min 1 ‖u‖ ≤ min 1 ‖u - w‖ := min_le_min le_rfl (norm_imag_le hr (by simp [hwr]))
    have hm0 : 0 < min 1 ‖u‖ := lt_min one_pos (norm_pos_iff.2 hu)
    rw [inv_DL_self, norm_mul]
    refine (mul_le_mul (inv_le g hm0 (hm.trans (g.low1 π π p p w hw u hr' (by linarith [g.big]))))
      (ratio0 hr) (norm_nonneg _) (div_nonneg g.Q0.le hm0.le)).trans ?_
    rw [div_mul_cancel₀ _ hm0.ne']

lemma diag3 (g : Gd W c i Q) {π : B.Form} (p : W.Pool c i π) (hz : ∀ w, ¬IsZeroInRegion W c i π π w) {u : ℂ}
    (hr : |u.re| ≤ qq W i) (hr2 : |u.re| ≤ 1 / 2) (hi : |u.im| ≤ 7 * W.H c i) :
    ‖(W.DL π π u)⁻¹‖ ≤ Q ^ 2 :=
  (diag g p hz hr hi).trans <| by
    rw [sq]; exact mul_le_mul_of_nonneg_left ((ratio3 hr2).trans g.hQ) g.Q0.le

lemma cancel (g : Gd W c i Q) {a b b' : B.Form} {v z u : ℂ} (pa : W.Pool c i a) (pb : W.Pool c i b)
    (pb' : W.Pool c i b') (ne : b ≠ b') (hz : ∀ w, ¬IsZeroInRegion W c i a a w) (hv : IsZeroInRegion W c i b b' v)
    (zr : z.re = 0) (zi : |z.im| ≤ 7 * W.H c i) (ur : |u.re| ≤ qq W i)
    (ui : |u.im| ≤ W.T i ^ (c.C₁ + 1)) (hd : ‖z‖ ≤ ‖u - v‖) :
    ‖(W.DL a a z)⁻¹‖ * ‖(W.DL b b' u)⁻¹‖ ≤ Q ^ 2 := by
  by_cases hu : z = 0
  · simp [hu, TowerWithFamilies.DL, sq_nonneg]
  have hm0 : 0 < min 1 ‖z‖ := lt_min one_pos (norm_pos_iff.2 hu)
  have h1 : ‖(W.DL a a z)⁻¹‖ ≤ Q * min 1 ‖z‖ :=
    (diag g pa hz (by rw [zr, abs_zero]; linarith [g.bq, g.e0, g.eb]) zi).trans
      (mul_le_mul_of_nonneg_left (ratio0 zr) g.Q0.le)
  have h2 : ‖(W.DL b b' u)⁻¹‖ ≤ Q / min 1 ‖z‖ := by
    rw [DL_eq_DD_of_ne ne]
    exact inv_le g hm0 ((min_le_min le_rfl hd).trans (g.low1 b b' pb pb' v hv u ur ui))
  refine (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg g.Q0.le hm0.le)).trans (le_of_eq ?_)
  field_simp

lemma couple_facts (g : Gd W c i Q) {M : Set B.Form} (hM : Choice W c i M) {p p' : B.Form} {w : ℂ}
    (hk : IsAdmissibleKind W c i M (.inr (p, p', w))) :
    W.Pool c i p ∧ W.Pool c i p' ∧ p ≠ p' ∧ p' ∈ M ∧ p ∉ M ∧ IsZeroInRegion W c i p p' w ∧ IsZeroInRegion W c i p' p (conj w) ∧
    w.re < 0 ∧ -ee W i ≤ w.re ∧
    (∀ q v, W.Pool c i q → IsZeroInRegion W c i p q v → q = p' ∧ v = w) ∧
    (∀ q v, W.Pool c i q → IsZeroInRegion W c i p' q v → q = p ∧ v = conj w) ∧
    (∀ q v, W.Pool c i q → IsZeroInRegion W c i q p v → q = p') ∧ (∀ q v, W.Pool c i q → IsZeroInRegion W c i q p' v → q = p) := by
  obtain ⟨hc, hm⟩ := hk
  obtain ⟨ne, hp, hp', _, hre, _⟩ := id hc
  have hz := g.coupleIsZeroInRegion _ _ _ hc
  have hz' := g.flip _ _ _ hp hp' hz
  refine ⟨hp, hp', ne, hm, fun h => (hM.1 _ _ _ hc).1 h hm, hz, hz', g.neg _ _ _ hp hp' hz, hre,
    fun q v hq h => g.uniq _ _ _ _ _ hp hq hp' h hz, fun q v hq h => g.uniq _ _ _ _ _ hp' hq hp h hz',
    fun q v hq h => (g.uniq _ _ _ _ _ hp hq hp' (g.flip _ _ _ hq hp h) hz).1,
    fun q v hq h => (g.uniq _ _ _ _ _ hp' hq hp (g.flip _ _ _ hq hp' h) hz').1⟩

end ArtinGaloisProofs.ContourWeightMass
