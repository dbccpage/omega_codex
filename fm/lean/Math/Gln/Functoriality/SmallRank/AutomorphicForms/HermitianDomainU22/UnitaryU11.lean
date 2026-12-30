import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.InteriorSummability
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.BoundedHolomorphicLimits
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
section
open ComplexConjugate
noncomputable section
namespace UniformisedCompactification.UnitaryOneOnePlace

structure UnitaryOneOne (a b c d : ℂ) : Prop where
  r1 : conj a * c + conj c * a = 0
  r2 : conj b * d + conj d * b = 0
  r3 : conj a * d + conj c * b = 1

def fz (z y1 y3 : ℂ) : ℂ := y1 - y3 * z
def gz (z y1 y3 : ℂ) : ℂ := y1 + y3 * conj z
def hp (x1 x3 y1 y3 : ℂ) : ℂ := conj x1 * y3 + conj x3 * y1
def rr (z : ℂ) : ℂ := -(z + conj z)

theorem conj_rr (z : ℂ) : conj (rr z) = rr z := by
  simp [rr, add_comm]

theorem rr_ne_zero_of_re_neg {z : ℂ} (hz : z.re < 0) : rr z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [rr] at this
  linarith

theorem polar (z x1 x3 y1 y3 : ℂ) : conj (fz z x1 x3) * fz z y1 y3 - conj (gz z x1 x3) * gz z y1 y3 =
    rr z * hp x1 x3 y1 y3 := by
  simp only [fz, gz, hp, rr, map_sub, map_add, map_mul, Complex.conj_conj]
  ring

theorem hp_act {a b c d : ℂ} (h : UnitaryOneOne a b c d) (x1 x3 y1 y3 : ℂ) :
    hp (a * x1 + b * x3) (c * x1 + d * x3) (a * y1 + b * y3) (c * y1 + d * y3) = hp x1 x3 y1 y3 := by
  have h3 := congrArg conj h.r3
  simp only [map_add, map_mul, Complex.conj_conj, map_one] at h3
  simp only [hp, map_add, map_mul]
  linear_combination (conj x1 * y1) * h.r1 + (conj x3 * y3) * h.r2 + (conj x1 * y3) * h.r3 +
    (conj x3 * y1) * h3

def al (a b c d z : ℂ) : ℂ := fz z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) / rr z
def ga (a b c d z : ℂ) : ℂ := gz z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) / rr z
def be (a b c d z : ℂ) : ℂ := fz z (a * z + b * 1) (c * z + d * 1) / rr z
def de (a b c d z : ℂ) : ℂ := gz z (a * z + b * 1) (c * z + d * 1) / rr z

theorem div_rel {r : ℂ} (hr : r ≠ 0) (hc : conj r = r) (f g f' g' : ℂ) :
    conj (f / r) * (f' / r) - conj (g / r) * (g' / r) = (conj f * f' - conj g * g') / (r * r) := by
  simp only [map_div₀, hc]
  field_simp

theorem unitaryOneOne_first_column_norm {a b c d z : ℂ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) :
    conj (al a b c d z) * al a b c d z - conj (ga a b c d z) * ga a b c d z = 1 := by
  have h0 := rr_ne_zero_of_re_neg hz
  have e := polar z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) (a * (-conj z) + b * 1)
    (c * (-conj z) + d * 1)
  rw [hp_act h] at e
  have e2 : hp (-conj z) 1 (-conj z) 1 = rr z := by simp [hp, rr]; ring
  rw [e2] at e
  simp only [al, ga]
  rw [div_rel h0 (conj_rr z), e]
  field_simp

theorem rel_nn {a b c d z : ℂ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) :
    conj (de a b c d z) * de a b c d z - conj (be a b c d z) * be a b c d z = 1 := by
  have h0 := rr_ne_zero_of_re_neg hz
  have e := polar z (a * z + b * 1) (c * z + d * 1) (a * z + b * 1) (c * z + d * 1)
  rw [hp_act h] at e
  have e2 : hp z 1 z 1 = - rr z := by simp [hp, rr]; ring
  rw [e2] at e
  simp only [de, be]
  rw [div_rel h0 (conj_rr z), ← neg_sub, ← neg_sub (conj _ * _)]
  rw [neg_sub, e]
  field_simp

theorem unitaryOneOne_columns_orthogonal {a b c d z : ℂ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) :
    conj (al a b c d z) * be a b c d z - conj (ga a b c d z) * de a b c d z = 0 := by
  have h0 := rr_ne_zero_of_re_neg hz
  have e := polar z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) (a * z + b * 1) (c * z + d * 1)
  rw [hp_act h] at e
  have e2 : hp (-conj z) 1 z 1 = 0 := by simp [hp]
  rw [e2, mul_zero] at e
  simp only [al, ga, be, de]
  rw [div_rel h0 (conj_rr z), e, zero_div]

theorem mul_conj_norm (x : ℂ) : conj x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj']; norm_cast

theorem rels {a b c d z : ℂ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) :
    ‖al a b c d z‖ ^ 2 = 1 + ‖ga a b c d z‖ ^ 2 ∧ ‖de a b c d z‖ ^ 2 = 1 + ‖ga a b c d z‖ ^ 2 ∧
      ‖be a b c d z‖ = ‖ga a b c d z‖ := by
  have h1 := unitaryOneOne_first_column_norm h hz
  have h2 := rel_nn h hz
  have h3 := unitaryOneOne_columns_orthogonal h hz
  rw [mul_conj_norm, mul_conj_norm] at h1 h2
  have h1' : ‖al a b c d z‖ ^ 2 - ‖ga a b c d z‖ ^ 2 = 1 := by exact_mod_cast h1
  have h2' : ‖de a b c d z‖ ^ 2 - ‖be a b c d z‖ ^ 2 = 1 := by exact_mod_cast h2
  have h3' : ‖al a b c d z‖ * ‖be a b c d z‖ = ‖ga a b c d z‖ * ‖de a b c d z‖ := by
    have := congrArg norm (sub_eq_zero.1 h3)
    simpa only [norm_mul, Complex.norm_conj] using this
  have h4 : ‖be a b c d z‖ ^ 2 = ‖ga a b c d z‖ ^ 2 := by
    have := congrArg (· ^ 2) h3'
    simp only [mul_pow] at this
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h4

def sc (c₀ z : ℂ) : ℂ := fz z c₀ 1 / rr z
def tc (c₀ z : ℂ) : ℂ := - gz z c₀ 1 / rr z

theorem sc_add {c₀ z : ℂ} (hz : z.re < 0) : sc c₀ z + tc c₀ z = 1 := by
  have h0 := rr_ne_zero_of_re_neg hz
  simp only [sc, tc, fz, gz]
  field_simp
  simp only [rr]; ring

theorem act_coord {a b c d z : ℂ} (c₀ : ℂ) (hz : z.re < 0) :
    fz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z =
      sc c₀ z * al a b c d z + tc c₀ z * be a b c d z ∧
    gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z =
      sc c₀ z * ga a b c d z + tc c₀ z * de a b c d z := by
  have h0 := rr_ne_zero_of_re_neg hz
  constructor <;>
  · simp only [sc, tc, al, ga, be, de, fz, gz]
    field_simp
    simp only [rr]; ring

theorem act_size {a b c d z : ℂ} (h : UnitaryOneOne a b c d) (c₀ : ℂ) (hz : z.re < 0) :
    ‖fz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2 =
      ‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2 + ‖sc c₀ z‖ ^ 2 - ‖tc c₀ z‖ ^ 2 := by
  have h0 := rr_ne_zero_of_re_neg hz
  have e1 := polar z (a * c₀ + b * 1) (c * c₀ + d * 1) (a * c₀ + b * 1) (c * c₀ + d * 1)
  rw [hp_act h] at e1
  have e2 := polar z c₀ 1 c₀ 1
  have e3 : conj (fz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z) * (fz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z) -
      conj (gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z) * (gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z) =
      conj (sc c₀ z) * sc c₀ z - conj (tc c₀ z) * tc c₀ z := by
    rw [div_rel h0 (conj_rr z), e1]
    simp only [sc, tc]
    rw [neg_div, map_neg, neg_mul_neg, div_rel h0 (conj_rr z), e2]
  rw [mul_conj_norm, mul_conj_norm, mul_conj_norm, mul_conj_norm] at e3
  have e4 : ‖fz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2 -
      ‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2 = ‖sc c₀ z‖ ^ 2 - ‖tc c₀ z‖ ^ 2 := by
    exact_mod_cast e3
  linarith

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open ComplexConjugate Filter Topology
noncomputable section
namespace UniformisedCompactification.UnitaryOneOnePlace

theorem eig {a b c d z : ℂ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) (h0 : ga a b c d z = 0) :
    ∃ l m : ℂ, ‖l‖ = 1 ∧ ‖m‖ = 1 ∧ a - c * z = l ∧ b - d * z = -z * l ∧ a + c * conj z = m ∧
      b + d * conj z = conj z * m := by
  obtain ⟨e1, e2, e3⟩ := rels h hz
  have hr := rr_ne_zero_of_re_neg hz
  rw [h0, norm_zero] at e1 e2 e3
  have hbe : be a b c d z = 0 := norm_eq_zero.1 e3
  refine ⟨al a b c d z, -de a b c d z, ?_, ?_, ?_⟩
  · have : ‖al a b c d z‖ ^ 2 = 1 ^ 2 := by simpa using e1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num)).1 this
  · have : ‖de a b c d z‖ ^ 2 = 1 ^ 2 := by simpa using e2
    rw [norm_neg]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num)).1 this
  have f1 : fz z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) = rr z * al a b c d z := by
    simp only [al]; field_simp
  have f2 : gz z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) = 0 := by
    simpa [ga, hr] using h0
  have f3 : fz z (a * z + b * 1) (c * z + d * 1) = 0 := by
    simpa [be, hr] using hbe
  have f4 : gz z (a * z + b * 1) (c * z + d * 1) = rr z * de a b c d z := by
    simp only [de]; field_simp
  generalize al a b c d z = A at *
  generalize de a b c d z = D at *
  simp only [fz, gz] at f1 f2 f3 f4
  have g1 : a - c * z = A := by
    apply mul_left_cancel₀ hr
    simp only [rr] at f1 ⊢
    linear_combination f1 - f3
  have g2 : a + c * conj z = -D := by
    apply mul_left_cancel₀ hr
    simp only [rr] at f4 ⊢
    linear_combination f2 - f4
  refine ⟨g1, ?_, g2, ?_⟩
  · rw [← g1]; linear_combination f3
  · rw [← g2]; linear_combination f2

theorem ent_bd {z : ℂ} (hz : z.re < 0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b c d : ℂ, UnitaryOneOne a b c d →
    ‖ga a b c d z‖ ≤ 1 → ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖c‖ ≤ B ∧ ‖d‖ ≤ B := by
  have hr := rr_ne_zero_of_re_neg hz
  have hR : 0 < ‖rr z‖ := norm_pos_iff.2 hr
  set R := ‖rr z‖ with hRd
  set Y := ‖z‖ with hY
  have hY0 : 0 ≤ Y := norm_nonneg _
  set Bc : ℝ := 6 / R
  set Ba : ℝ := (3 * R + 6 * Y) / R
  set Bd : ℝ := 3 + Bc * Y
  set Bb : ℝ := 2 * R + 3 * Y + Ba * Y
  have hBc : 0 ≤ Bc := by positivity
  have hBa : 0 ≤ Ba := by positivity
  have hBd : 0 ≤ Bd := by positivity
  have hBb : 0 ≤ Bb := by positivity
  refine ⟨Ba + Bb + Bc + Bd, by positivity, fun a b c d h hg => ?_⟩
  obtain ⟨e1, e2, e3⟩ := rels h hz
  have hA : ‖al a b c d z‖ ≤ 2 := by
    have : ‖ga a b c d z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ga a b c d z)]
    nlinarith [norm_nonneg (al a b c d z)]
  have hD : ‖de a b c d z‖ ≤ 2 := by
    have : ‖ga a b c d z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ga a b c d z)]
    nlinarith [norm_nonneg (de a b c d z)]
  have hB : ‖be a b c d z‖ ≤ 1 := e3 ▸ hg
  have f1 : fz z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) = rr z * al a b c d z := by
    simp only [al]; field_simp
  have f2 : gz z (a * (-conj z) + b * 1) (c * (-conj z) + d * 1) = rr z * ga a b c d z := by
    simp only [ga]; field_simp
  have f3 : fz z (a * z + b * 1) (c * z + d * 1) = rr z * be a b c d z := by
    simp only [be]; field_simp
  have f4 : gz z (a * z + b * 1) (c * z + d * 1) = rr z * de a b c d z := by
    simp only [de]; field_simp
  generalize al a b c d z = A at *
  generalize ga a b c d z = G at *
  generalize be a b c d z = E at *
  generalize de a b c d z = D at *
  simp only [fz, gz] at f1 f2 f3 f4
  have k1 : c * (-conj z) + d = A - G := by
    apply mul_left_cancel₀ hr
    simp only [rr] at f1 f2 ⊢
    linear_combination f1 - f2
  have k2 : c * z + d = E - D := by
    apply mul_left_cancel₀ hr
    simp only [rr] at f3 f4 ⊢
    linear_combination f3 - f4
  have k3 : a * (-conj z) + b = rr z * A + (A - G) * z := by
    linear_combination f1 + z * k1
  have k4 : a * z + b = rr z * E + (E - D) * z := by
    linear_combination f3 + z * k2
  have ec : rr z * c = A - G - (E - D) := by
    simp only [rr]; linear_combination k1 - k2
  have ea : rr z * a = rr z * A + (A - G) * z - (rr z * E + (E - D) * z) := by
    have hrr : rr z = -(z + conj z) := rfl
    linear_combination k3 - k4 + a * hrr
  have n1 : ‖A - G‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have n2 : ‖E - D‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have hc : ‖c‖ ≤ Bc := by
    rw [le_div_iff₀ hR, mul_comm, hRd, ← norm_mul, ec]
    exact (norm_sub_le _ _).trans (by linarith)
  have n3 : ‖rr z * A + (A - G) * z‖ ≤ 2 * R + 3 * Y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have : ‖A - G‖ * ‖z‖ ≤ 3 * Y := mul_le_mul_of_nonneg_right n1 hY0
    nlinarith
  have n4 : ‖rr z * E + (E - D) * z‖ ≤ R + 3 * Y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have : ‖E - D‖ * ‖z‖ ≤ 3 * Y := mul_le_mul_of_nonneg_right n2 hY0
    nlinarith
  have ha : ‖a‖ ≤ Ba := by
    rw [le_div_iff₀ hR, mul_comm, hRd, ← norm_mul, ea]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb : ‖b‖ ≤ Bb := by
    have : b = rr z * A + (A - G) * z + a * conj z := by linear_combination k3
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    have : ‖a‖ * ‖z‖ ≤ Ba * Y := mul_le_mul_of_nonneg_right ha hY0
    linarith
  have hd : ‖d‖ ≤ Bd := by
    have : d = A - G + c * conj z := by linear_combination k1
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    have : ‖c‖ * ‖z‖ ≤ Bc * Y := mul_le_mul_of_nonneg_right hc hY0
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem y_low {a b c d z c₀ : ℂ} {ε : ℝ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) (ht : ‖tc c₀ z‖ ≤ ε)
    (hε : ε ≤ 1) :
    (1 - ε) * ‖ga a b c d z‖ - ε * (1 + ‖ga a b c d z‖) ≤
      ‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ := by
  rw [(act_coord c₀ hz).2]
  obtain ⟨-, e2, -⟩ := rels h hz
  have hs : 1 - ε ≤ ‖sc c₀ z‖ := by
    have : sc c₀ z = 1 - tc c₀ z := by rw [← sc_add (c₀ := c₀) hz]; ring
    rw [this]
    have := norm_sub_norm_le (1 : ℂ) (tc c₀ z)
    simp only [norm_one] at this
    linarith
  have hd : ‖de a b c d z‖ ≤ 1 + ‖ga a b c d z‖ := by
    have h0 := norm_nonneg (ga a b c d z)
    nlinarith [norm_nonneg (de a b c d z)]
  have h0 := norm_nonneg (ga a b c d z)
  have h1 := norm_sub_norm_le (sc c₀ z * ga a b c d z) (-(tc c₀ z * de a b c d z))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul] at h1
  have h2 : (1 - ε) * ‖ga a b c d z‖ ≤ ‖sc c₀ z‖ * ‖ga a b c d z‖ := mul_le_mul_of_nonneg_right hs h0
  have h3 : ‖tc c₀ z‖ * ‖de a b c d z‖ ≤ ε * (1 + ‖ga a b c d z‖) :=
    mul_le_mul ht hd (norm_nonneg _) ((norm_nonneg _).trans ht)
  linarith

theorem size_low {a b c d z c₀ : ℂ} {ε : ℝ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) (ht : ‖tc c₀ z‖ ≤ ε)
    (hε : ε ≤ 1 / 2) :
    (1 - 2 * ε) * (1 + ‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2) ≤
      ‖fz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2 := by
  rw [act_size h c₀ hz]
  have hs : sc c₀ z = 1 - tc c₀ z := by rw [← sc_add (c₀ := c₀) hz]; ring
  have e : ‖sc c₀ z‖ ^ 2 - ‖tc c₀ z‖ ^ 2 = 1 - 2 * (tc c₀ z).re := by
    rw [hs]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  have hre : (tc c₀ z).re ≤ ε := (Complex.re_le_norm _).trans ht
  have h0 : 0 ≤ ‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1) / rr z‖ ^ 2 := by positivity
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans ht
  nlinarith

theorem s_up {z c₀ : ℂ} {ε : ℝ} (hz : z.re < 0) (ht : ‖tc c₀ z‖ ≤ ε) : ‖sc c₀ z‖ ^ 2 ≤ (1 + ε) ^ 2 := by
  have hs : sc c₀ z = 1 - tc c₀ z := by rw [← sc_add (c₀ := c₀) hz]; ring
  have : ‖sc c₀ z‖ ≤ 1 + ε := by
    rw [hs]
    refine (norm_sub_le _ _).trans ?_
    simpa using ht
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem prod_gt {ι : Type} [Fintype ι] (T S Y : ι → ℝ) (ε θ : ℝ) (hε : ε ≤ 1 / 4) (hε0 : 0 ≤ ε)
    (hT : ∀ i, (1 - 2 * ε) * (1 + Y i ^ 2) ≤ T i) (hS0 : ∀ i, 0 ≤ S i)
    (hS : ∀ i, S i ≤ (1 + ε) ^ 2) (hθ0 : 0 ≤ θ) (hY0 : ∀ i, 0 ≤ Y i) (i₀ : ι) (hY : θ ≤ Y i₀)
    (hc : (1 + ε) ^ (2 * Fintype.card ι) < (1 - 2 * ε) ^ Fintype.card ι * (1 + θ ^ 2)) :
    ∏ i, S i < ∏ i, T i := by
  classical
  have h1 : ∏ i, S i ≤ (1 + ε) ^ (2 * Fintype.card ι) := by
    calc ∏ i, S i ≤ ∏ _i : ι, (1 + ε) ^ 2 := Finset.prod_le_prod₀ (fun i _ => hS0 i) fun i _ => hS i
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hq : 0 ≤ 1 - 2 * ε := by linarith
  have h2 : ∏ i, ((1 - 2 * ε) * (1 + Y i ^ 2)) ≤ ∏ i, T i :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hT i
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h2
  have h3 : 1 + θ ^ 2 ≤ ∏ i, (1 + Y i ^ 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h4 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + Y i ^ 2) := by
      calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by nlinarith [sq_nonneg (Y i)]
    have h5 : 1 + θ ^ 2 ≤ 1 + Y i₀ ^ 2 := by
      have := pow_le_pow_left₀ hθ0 hY 2
      linarith
    nlinarith [sq_nonneg θ]
  have h6 : (1 - 2 * ε) ^ Fintype.card ι * (1 + θ ^ 2) ≤
      (1 - 2 * ε) ^ Fintype.card ι * ∏ i, (1 + Y i ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem exists_eps (d : ℕ) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ (1 + ε) ^ (2 * d) < (1 - 2 * ε) ^ d * (1 + θ ^ 2) := by
  have hc : Continuous fun ε : ℝ => (1 - 2 * ε) ^ d * (1 + θ ^ 2) - (1 + ε) ^ (2 * d) := by fun_prop
  have h0 : (0 : ℝ) < (fun ε : ℝ => (1 - 2 * ε) ^ d * (1 + θ ^ 2) - (1 + ε) ^ (2 * d)) 0 := by
    simp; positivity
  have hev := (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨ε, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT hη)).exists
  exact ⟨ε, h2.1, h2.2.le, by simpa using h1⟩

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryOneOnePlace
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

abbrev i0 : RankFourIndex := Sum.inl 0
abbrev i1 : RankFourIndex := Sum.inl 1
abbrev i2 : RankFourIndex := Sum.inr 0
abbrev i3 : RankFourIndex := Sum.inr 1

theorem sum_rankFourIndex {M : Type} [AddCommMonoid M] (f : RankFourIndex → M) : ∑ i, f i = f i0 + f i1 + (f i2 + f i3) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two]

theorem form_ent (D : Matrix RankFourIndex RankFourIndex ℂ) (j k : RankFourIndex) : (Dᴴ * Sfm ℂ * D) j k =
    conj (D i0 j) * D i2 k + conj (D i1 j) * D i3 k + conj (D i2 j) * D i0 k + conj (D i3 j) * D i1 k := by
  simp only [Matrix.mul_apply, sum_rankFourIndex, conjTranspose_apply, Sfm, fromBlocks, of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply, i0, i1, i2, i3]
  simp
  ring

theorem block_place {D : Matrix RankFourIndex RankFourIndex ℂ} (hD : Dᴴ * Sfm ℂ * D = Sfm ℂ)
    (hc : ∀ i, i ≠ i0 → D i i0 = 0) :
    (∀ k, k ≠ i2 → D i2 k = 0) ∧ UnitaryOneOne (D i1 i1) (D i1 i3) (D i3 i1) (D i3 i3) := by
  have e : ∀ j k, conj (D i0 j) * D i2 k + conj (D i1 j) * D i3 k + conj (D i2 j) * D i0 k +
      conj (D i3 j) * D i1 k = Sfm ℂ j k := fun j k => by rw [← form_ent, hD]
  have c1 := hc i1 (by simp)
  have c2 := hc i2 (by simp)
  have c3 := hc i3 (by simp)
  have hu : conj (D i0 i0) * D i2 i2 = 1 := by
    have := e i0 i2
    simpa [c1, c2, c3, Sfm] using this
  have hu0 : conj (D i0 i0) ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hr : ∀ k, k ≠ i2 → D i2 k = 0 := by
    intro k hk
    have := e i0 k
    simp only [c1, c2, c3, map_zero, zero_mul, add_zero] at this
    have h0 : Sfm ℂ i0 k = 0 := by
      rcases k with k | k
      · simp [Sfm]
      · have : k ≠ 0 := fun h => hk (by rw [h])
        simp [Sfm, Matrix.one_apply, this.symm]
    rw [h0] at this
    exact (mul_eq_zero.1 this).resolve_left hu0
  have r1 := hr i1 (by simp)
  have r3 := hr i3 (by simp)
  refine ⟨hr, ⟨?_, ?_, ?_⟩⟩
  · have := e i1 i1
    simpa [r1, c1, c2, c3, Sfm, add_comm, mul_comm] using this
  · have := e i3 i3
    simpa [r3, r1, c1, c2, c3, Sfm, add_comm, mul_comm] using this
  · have := e i1 i3
    simpa [r3, r1, c1, c2, c3, Sfm, add_comm, mul_comm] using this

theorem uni_mul {a b : GL RankFourIndex F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  have ha' : (a.val.map (cmConj F))ᵀ * Sfm F * a.val = Sfm F := ha
  have hb' : (b.val.map (cmConj F))ᵀ * Sfm F * b.val = Sfm F := hb
  show ((a * b).val.map (cmConj F))ᵀ * Sfm F * (a * b).val = Sfm F
  rw [Units.val_mul, Matrix.map_mul, transpose_mul]
  calc (b.val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ * Sfm F * (a.val * b.val) =
      (b.val.map (cmConj F))ᵀ * ((a.val.map (cmConj F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha', hb']

def cjG (g : GL RankFourIndex F) (Γ : Subgroup (GL RankFourIndex F)) : Subgroup (GL RankFourIndex F) :=
  Γ.map (MulAut.conj g⁻¹).toMonoidHom

def ginv (g : GL RankFourIndex F) : (RankFourIndex → F) →ₗ[𝓞 F] (RankFourIndex → F) := (g⁻¹.val.mulVecLin).restrictScalars (𝓞 F)

theorem inverseAction_apply₂ (g : GL RankFourIndex F) (v : RankFourIndex → F) : ginv g v = g⁻¹.val *ᵥ v := rfl

def cjL (g : GL RankFourIndex F) (Λ : Submodule (𝓞 F) (RankFourIndex → F)) : Submodule (𝓞 F) (RankFourIndex → F) := Λ.map (ginv g)

theorem conj_mem_conjugateSubgroup {g γ : GL RankFourIndex F} {Γ : Subgroup (GL RankFourIndex F)} (h : γ ∈ Γ) : g⁻¹ * γ * g ∈ cjG g Γ :=
  ⟨γ, h, by simp [MulAut.conj_apply]⟩

theorem mv_cancel (g : GL RankFourIndex F) (v : RankFourIndex → F) : g.val *ᵥ (g⁻¹.val *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp

theorem mv_cancel' (g : GL RankFourIndex F) (v : RankFourIndex → F) : g⁻¹.val *ᵥ (g.val *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp

theorem mv_nsmul (A : Matrix RankFourIndex RankFourIndex F) (n : ℕ) (v : RankFourIndex → F) : A *ᵥ (n • v) = n • (A *ᵥ v) := by
  rw [← Nat.cast_smul_eq_nsmul F, mulVec_smul, Nat.cast_smul_eq_nsmul]

theorem arithmetic_conjugate {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {g : GL RankFourIndex F} (hg : IsUni g) : Arith (cjG g Γ) (cjL g Λ) n := by
  have hgi : IsUni g⁻¹ := uni_inverse hg
  refine ⟨?_, hA.fg.map _, ?_, hA.ten, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have : (MulAut.conj g⁻¹).toMonoidHom γ = g⁻¹ * γ * g := by simp [MulAut.conj_apply]
    rw [this]
    exact uni_mul (uni_mul hgi (hA.uni γ hγ)) hg
  · have e : ((cjL g Λ : Submodule (𝓞 F) (RankFourIndex → F)) : Set (RankFourIndex → F)) = g⁻¹.val.mulVecLin '' (Λ : Set (RankFourIndex → F)) := by
      ext v; simp [cjL, ginv]
    rw [e, ← Submodule.map_span, hA.span, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨g.val *ᵥ v, by simpa using mv_cancel' g v⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', e⟩ := hA.lev γ hγ y hy
    refine ⟨ginv g y', Submodule.mem_map_of_mem hy', ?_⟩
    have e1 : ((MulAut.conj g⁻¹).toMonoidHom γ).val *ᵥ ginv g y = g⁻¹.val *ᵥ (γ.val *ᵥ y) := by
      simp only [inverseAction_apply₂, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Units.val_mul]
      rw [← mulVec_mulVec, ← mulVec_mulVec, mv_cancel]
    rw [e1, inverseAction_apply₂, inverseAction_apply₂, ← mulVec_sub, e, mv_nsmul]
  · obtain ⟨m, hm, hc⟩ := hA.cong
    refine ⟨m, hm, fun γ hu hl => ?_⟩
    have hmem : g * γ * g⁻¹ ∈ Γ := by
      refine hc _ (uni_mul (uni_mul hg hu) hgi) fun y hy => ?_
      obtain ⟨v', ⟨y', hy', rfl⟩, e⟩ := hl (ginv g y) (Submodule.mem_map_of_mem hy)
      refine ⟨y', hy', ?_⟩
      have e1 := congrArg (fun x => g.val *ᵥ x) e
      simp only [inverseAction_apply₂, mulVec_sub, mv_nsmul, mv_cancel] at e1
      rw [← e1]
      simp only [Units.val_mul, ← mulVec_mulVec]
    exact ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem int_of_stable {K : Type} [Field K] [CharZero K] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG)
    (P : Submodule ℤ (RankFourIndex → F)) (hP : ∀ v ∈ P, v ∈ Λ) (φ : (RankFourIndex → F) →ₗ[ℤ] K) (x : K)
    {v₀ : RankFourIndex → F} (hv₀ : v₀ ∈ P) (h0 : φ v₀ ≠ 0) (hst : ∀ v ∈ P, ∃ v' ∈ P, φ v' = x * φ v) :
    IsIntegral ℤ x := by
  have : Module.Finite (𝓞 F) Λ := Module.Finite.iff_fg.2 hfg
  have : Module.Finite ℤ Λ := Module.Finite.trans (𝓞 F) Λ
  have : IsNoetherian ℤ Λ := isNoetherian_of_isNoetherianRing_of_finite ℤ Λ
  have hsub : Λ.subtype.restrictScalars ℤ = (Λ.restrictScalars ℤ).subtype := rfl
  have hPfg : P.FG := by
    have h1 : (P.comap (Λ.subtype.restrictScalars ℤ)).FG := IsNoetherian.noetherian _
    have h2 := h1.map (Λ.subtype.restrictScalars ℤ)
    have h3 : (P.comap (Λ.subtype.restrictScalars ℤ)).map (Λ.subtype.restrictScalars ℤ) = P := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hv; exact ⟨⟨v, hP v hv⟩, hv, rfl⟩
    rwa [h3] at h2
  refine isIntegral_of_smul_mem_submodule (R := ℤ) (A := K) (M := K) (P.map φ) ?_ (hPfg.map φ) x ?_
  · intro hb
    have : φ v₀ ∈ P.map φ := Submodule.mem_map_of_mem hv₀
    rw [hb] at this
    exact h0 (by simpa using this)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v', hv', e⟩ := hst v hv
    exact ⟨v', hv', by simpa [smul_eq_mul] using e⟩

theorem zero_of_small {t : F} (hi : IsIntegral ℤ t) (hs : ∀ w : InfinitePlace F, w t < 1) : t = 0 := by
  classical
  obtain ⟨y, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 hi
  by_contra h0
  have hy : y ≠ 0 := fun e => h0 (by simp [e])
  have h1 := one_le_prod hy
  have h2 : ∏ w : InfinitePlace F, w (algebraMap (𝓞 F) F y) ^ 2 < 1 := by
    obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
    have e1 : ∏ w ∈ Finset.univ.erase w₀, w (algebraMap (𝓞 F) F y) ^ 2 ≤ 1 :=
      Finset.prod_le_one₀ (fun w _ => by positivity) fun w _ =>
        pow_le_one₀ (by positivity) (hs w).le
    have e0 : 0 ≤ ∏ w ∈ Finset.univ.erase w₀, w (algebraMap (𝓞 F) F y) ^ 2 :=
      Finset.prod_nonneg fun w _ => by positivity
    have e2 : w₀ (algebraMap (𝓞 F) F y) ^ 2 < 1 := pow_lt_one₀ (by positivity) (hs w₀) (by norm_num)
    have e3 : 0 ≤ w₀ (algebraMap (𝓞 F) F y) ^ 2 := by positivity
    nlinarith
  exact absurd h1 (not_le.2 h2)

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryOneOnePlace
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem mv_coord (A : Matrix RankFourIndex RankFourIndex F) (v : RankFourIndex → F) (i : RankFourIndex) :
    (A *ᵥ v) i = A i i0 * v i0 + A i i1 * v i1 + (A i i2 * v i2 + A i i3 * v i3) := by
  simp only [mulVec, dotProduct, sum_rankFourIndex]

theorem block_F {δ : GL RankFourIndex F} (hu : IsUni δ) (hc : ∀ i, i ≠ i0 → δ.val i i0 = 0) :
    (∀ k, k ≠ i2 → δ.val i2 k = 0) ∧ ∀ w : InfinitePlace F,
      UnitaryOneOne (w.embedding (δ.val i1 i1)) (w.embedding (δ.val i1 i3)) (w.embedding (δ.val i3 i1))
        (w.embedding (δ.val i3 i3)) := by
  have h : ∀ w : InfinitePlace F, _ := fun w => block_place (MajorantFiniteness.uni_place hu w)
    (fun i hi => by simp [hc i hi])
  refine ⟨?_, fun w => (h w).2⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  intro k hk
  have := (h w).1 k hk
  simpa using this

def coordinateVanishingSublattice (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (S : Set RankFourIndex) : Submodule ℤ (RankFourIndex → F) where
  carrier := {v | v ∈ Λ ∧ ∀ i ∈ S, v i = 0}
  add_mem' := fun {a b} ha hb => ⟨Λ.add_mem ha.1 hb.1, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨Λ.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c x hx => ⟨zsmul_mem hx.1 c, fun i hi => by simp [hx.2 i hi]⟩

theorem single_mem {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    (j : RankFourIndex) : ∃ v ∈ Λ, v j ≠ 0 ∧ ∀ i, i ≠ j → v i = 0 := by
  obtain ⟨d, hd, hm⟩ := den_span hA.span (Pi.single j 1)
  refine ⟨_, hm, ?_, fun i hi => ?_⟩
  · simpa [Algebra.smul_def] using hd
  · simp [Algebra.smul_def, Pi.single_apply, hi]

theorem u_int {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {δ : GL RankFourIndex F} (hδ : δ ∈ Γ) (hc : ∀ i, i ≠ i0 → δ.val i i0 = 0) :
    IsIntegral ℤ (δ.val i0 i0) := by
  obtain ⟨v₀, h1, h2, h3⟩ := single_mem hA i0
  have hs : ∀ v : RankFourIndex → F, (∀ i, i ≠ i0 → v i = 0) → ∀ i, (δ.val *ᵥ v) i = δ.val i i0 * v i0 := by
    intro v hv i
    rw [mv_coord, hv i1 (by simp), hv i2 (by simp), hv i3 (by simp)]
    simp
  refine int_of_stable hA.fg (coordinateVanishingSublattice Λ {i | i ≠ i0}) (fun v hv => hv.1) (LinearMap.proj i0)
    (δ.val i0 i0) (v₀ := v₀) ⟨h1, h3⟩ h2 fun v hv => ?_
  refine ⟨δ.val *ᵥ v, ⟨lat_pres hA hδ hv.1, fun i hi => ?_⟩, ?_⟩
  · rw [hs v hv.2, hc i hi, zero_mul]
  · simp [hs v hv.2]

theorem inv_col {δ : GL RankFourIndex F} (hc : ∀ i, i ≠ i0 → δ.val i i0 = 0) :
    (∀ i, i ≠ i0 → δ⁻¹.val i i0 = 0) ∧ δ⁻¹.val i0 i0 * δ.val i0 i0 = 1 := by
  have h : ∀ i, (δ⁻¹.val * δ.val) i i0 = δ⁻¹.val i i0 * δ.val i0 i0 := by
    intro i
    rw [Matrix.mul_apply, sum_rankFourIndex, hc i1 (by simp), hc i2 (by simp), hc i3 (by simp)]
    simp
  have h1 : δ⁻¹.val * δ.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; simp
  have h2 : δ⁻¹.val i0 i0 * δ.val i0 i0 = 1 := by rw [← h, h1]; simp
  refine ⟨fun i hi => ?_, h2⟩
  have h3 := h i
  rw [h1, Matrix.one_apply_ne hi] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_right (right_ne_zero_of_mul_eq_one h2)

theorem u_norm {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {δ : GL RankFourIndex F} (hδ : δ ∈ Γ) (hc : ∀ i, i ≠ i0 → δ.val i i0 = 0) :
    ∏ w : InfinitePlace F, ‖w.embedding (δ.val i0 i0)‖ = 1 := by
  obtain ⟨hc', hm⟩ := inv_col hc
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 (u_int hA hδ hc)
  obtain ⟨y', hy'⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 (u_int hA (inv_mem hδ) hc')
  have hu0 : δ.val i0 i0 ≠ 0 := right_ne_zero_of_mul_eq_one hm
  have hu1 : δ⁻¹.val i0 i0 ≠ 0 := left_ne_zero_of_mul_eq_one hm
  have a1 := one_le_prod (F := F) (y := y) (fun e => hu0 (by rw [← hy, e]; simp))
  have a2 := one_le_prod (F := F) (y := y') (fun e => hu1 (by rw [← hy', e]; simp))
  have e1 : ∀ w : InfinitePlace F, w ((y : 𝓞 F) : F) = ‖w.embedding (δ.val i0 i0)‖ := fun w => by
    rw [InfinitePlace.norm_embedding_eq, ← hy]
  have e2 : ∀ w : InfinitePlace F, w ((y' : 𝓞 F) : F) = ‖w.embedding (δ⁻¹.val i0 i0)‖ := fun w => by
    rw [InfinitePlace.norm_embedding_eq, ← hy']
  simp only [e1, e2, Finset.prod_pow] at a1 a2
  set p := ∏ w : InfinitePlace F, ‖w.embedding (δ.val i0 i0)‖ with hp
  set p' := ∏ w : InfinitePlace F, ‖w.embedding (δ⁻¹.val i0 i0)‖ with hp'
  have hpp : p' * p = 1 := by
    rw [hp, hp', ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    rw [← norm_mul, ← map_mul, hm]; simp
  have p0 : 0 ≤ p := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have p0' : 0 ≤ p' := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have b1 : 1 ≤ p := by nlinarith
  have b2 : 1 ≤ p' := by nlinarith
  nlinarith

theorem int_eig {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {δ : GL RankFourIndex F} (hδ : δ ∈ Γ) (hc : ∀ i, i ≠ i0 → δ.val i i0 = 0) (w : InfinitePlace F) (ρ κ : ℂ)
    (h1 : w.embedding (δ.val i1 i1) + ρ * w.embedding (δ.val i3 i1) = κ)
    (h2 : w.embedding (δ.val i1 i3) + ρ * w.embedding (δ.val i3 i3) = ρ * κ) :
    IsIntegral ℤ ((κ - 1) / (n : ℂ)) := by
  obtain ⟨hrow, -⟩ := block_F (hA.uni δ hδ) hc
  have hn : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by have := hA.ten; omega
    exact_mod_cast this
  have hnF : (n : F) ≠ 0 := by
    have : n ≠ 0 := by have := hA.ten; omega
    exact_mod_cast this
  let φ : (RankFourIndex → F) →ₗ[ℤ] ℂ := AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun v =>
    w.embedding (v i1) + ρ * w.embedding (v i3)) (fun a b => by simp only [Pi.add_apply, map_add]; ring))
  have hφ : ∀ v, φ v = w.embedding (v i1) + ρ * w.embedding (v i3) := fun _ => rfl
  obtain ⟨v₀, a1, a2, a3⟩ := single_mem hA i1
  refine int_of_stable hA.fg (coordinateVanishingSublattice Λ {i2}) (fun v hv => hv.1) φ _ (v₀ := v₀)
    ⟨a1, fun i hi => a3 i (by rw [Set.mem_singleton_iff.1 hi]; simp)⟩ ?_ fun v hv => ?_
  · rw [hφ, a3 i3 (by simp)]
    simpa using a2
  · obtain ⟨v', hv', e⟩ := hA.lev δ hδ v hv.1
    have hv2 : v i2 = 0 := hv.2 i2 rfl
    have c1 : (δ.val *ᵥ v) i1 = δ.val i1 i1 * v i1 + δ.val i1 i3 * v i3 := by
      rw [mv_coord, hc i1 (by simp), hv2]; ring
    have c3 : (δ.val *ᵥ v) i3 = δ.val i3 i1 * v i1 + δ.val i3 i3 * v i3 := by
      rw [mv_coord, hc i3 (by simp), hv2]; ring
    have c2 : (δ.val *ᵥ v) i2 = 0 := by
      rw [mv_coord, hrow i0 (by simp), hrow i1 (by simp), hrow i3 (by simp), hv2]; ring
    have ei : ∀ i, (δ.val *ᵥ v) i - v i = (n : F) * v' i := by
      intro i
      have := congrFun e i
      simpa [nsmul_eq_mul] using this
    refine ⟨v', ⟨hv', fun i hi => ?_⟩, ?_⟩
    · rw [Set.mem_singleton_iff.1 hi]
      have := ei i2
      rw [c2, hv2, sub_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hnF
    · have k1 := congrArg w.embedding (ei i1)
      have k3 := congrArg w.embedding (ei i3)
      rw [c1] at k1
      rw [c3] at k3
      simp only [map_sub, map_add, map_mul, map_natCast] at k1 k3
      rw [hφ, hφ]
      field_simp
      linear_combination (-1 : ℂ) * k1 - ρ * k3 + w.embedding (v i1) * h1 + w.embedding (v i3) * h2

theorem free_blk {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {δ : GL RankFourIndex F} (hδ : δ ∈ Γ) (hc : ∀ i, i ≠ i0 → δ.val i i0 = 0) {z : InfinitePlace F → ℂ}
    (hz : ∀ w, (z w).re < 0)
    (h0 : ∀ w : InfinitePlace F, ga (w.embedding (δ.val i1 i1)) (w.embedding (δ.val i1 i3))
      (w.embedding (δ.val i3 i1)) (w.embedding (δ.val i3 i3)) (z w) = 0) :
    δ.val i1 i1 = 1 ∧ δ.val i1 i3 = 0 ∧ δ.val i3 i1 = 0 ∧ δ.val i3 i3 = 1 := by
  obtain ⟨-, hU⟩ := block_F (hA.uni δ hδ) hc
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hA.ten
  have hn : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by have := hA.ten; omega
    exact_mod_cast this
  have hnF : (n : F) ≠ 0 := by
    have : n ≠ 0 := by have := hA.ten; omega
    exact_mod_cast this
  choose l m hl hm e1 e2 e3 e4 using fun w => eig (hU w) (hz w) (h0 w)
  set t : F := (δ.val i1 i1 + δ.val i3 i3 - 2) / n with ht
  have htw : ∀ w : InfinitePlace F, w.embedding t = (l w - 1) / n + (m w - 1) / n := by
    intro w
    have hr := rr_ne_zero_of_re_neg (hz w)
    have e5 : w.embedding (δ.val i1 i1) + w.embedding (δ.val i3 i3) = l w + m w := by
      apply mul_left_cancel₀ hr
      have hrr : rr (z w) = -(z w + conj (z w)) := rfl
      rw [hrr]
      linear_combination (-conj (z w)) * e1 w - (z w) * e3 w + e2 w - e4 w 
    simp only [ht, map_div₀, map_sub, map_add, map_natCast, map_ofNat, e5]
    field_simp
    ring
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hint : IsIntegral ℤ t := by
    have i1' := int_eig hA hδ hc w₀ (-(z w₀)) (l w₀) (by rw [← e1]; ring) (by rw [mul_comm _ (l w₀), mul_neg, mul_comm (l w₀), ← neg_mul, ← e2]; ring)
    have i2' := int_eig hA hδ hc w₀ (conj (z w₀)) (m w₀) (by rw [← e3]; ring) (by rw [← e4]; ring)
    have i3' := i1'.add i2'
    rw [← htw] at i3'
    exact (isIntegral_algHom_iff (w₀.embedding.toIntAlgHom) w₀.embedding.injective).1 i3'
  have ht0 : t = 0 := by
    refine zero_of_small hint fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq, htw, ← add_div, norm_div, Complex.norm_natCast,
      div_lt_one (by linarith)]
    have : ‖l w - 1 + (m w - 1)‖ ≤ 4 := by
      refine (norm_add_le _ _).trans ?_
      have a1 := norm_sub_le (l w) 1
      have a2 := norm_sub_le (m w) 1
      rw [hl w, norm_one] at a1
      rw [hm w, norm_one] at a2
      linarith
    linarith
  have hlm : ∀ w, l w = 1 ∧ m w = 1 := by
    intro w
    have h2 : l w + m w = 2 := by
      have := htw w
      rw [ht0, map_zero] at this
      field_simp at this
      linear_combination -this
    have hre : (l w).re + (m w).re = 2 := by simpa using congrArg Complex.re h2
    have hl1 := Complex.re_le_norm (l w)
    have hm1 := Complex.re_le_norm (m w)
    rw [hl w] at hl1
    rw [hm w] at hm1
    have hlr : (l w).re = 1 := by linarith
    have hmr : (m w).re = 1 := by linarith
    have q1 : ‖l w‖ ^ 2 = 1 := by rw [hl w]; norm_num
    have q2 : ‖m w‖ ^ 2 = 1 := by rw [hm w]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, hlr] at q1
    rw [Complex.sq_norm, Complex.normSq_apply, hmr] at q2
    have li : (l w).im = 0 := by nlinarith
    have mi : (m w).im = 0 := by nlinarith
    exact ⟨Complex.ext (by simpa using hlr) (by simpa using li), Complex.ext (by simpa using hmr) (by simpa using mi)⟩
  obtain ⟨l1, m1⟩ := hlm w₀
  have hr := rr_ne_zero_of_re_neg (hz w₀)
  have hrr : rr (z w₀) = -(z w₀ + conj (z w₀)) := rfl
  have f1 := e1 w₀
  have f2 := e2 w₀
  have f3 := e3 w₀
  have f4 := e4 w₀
  rw [l1] at f1 f2
  rw [m1] at f3 f4
  have c0 : w₀.embedding (δ.val i3 i1) = 0 := by
    apply mul_left_cancel₀ hr
    rw [hrr]; linear_combination f1 - f3
  have d1 : w₀.embedding (δ.val i3 i3) = 1 := by
    apply mul_left_cancel₀ hr
    rw [hrr]; linear_combination f2 - f4
  have a1 : w₀.embedding (δ.val i1 i1) = 1 := by rw [c0] at f1; simpa using f1
  have b0 : w₀.embedding (δ.val i1 i3) = 0 := by rw [d1] at f2; linear_combination f2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w₀.embedding.injective (by simpa using a1)
  · exact w₀.embedding.injective (by simpa using b0)
  · exact w₀.embedding.injective (by simpa using c0)
  · exact w₀.embedding.injective (by simpa using d1)

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryOneOnePlace
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem exists_approx (c₀ : InfinitePlace F → ℂ) (e : InfinitePlace F → ℝ) (he : ∀ w, 0 < e w) :
    ∃ c : F, ∀ w : InfinitePlace F, ‖w.embedding c - c₀ w‖ < e w := by
  let Ψ : InfiniteAdeleRing F → (InfinitePlace F → ℂ) := fun y w =>
    InfinitePlace.Completion.extensionEmbedding w (y w)
  have hc : Continuous Ψ := continuous_pi fun w =>
    (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)
  have hs : Function.Surjective Ψ := fun y => by
    have h : ∀ w : InfinitePlace F, ∃ x, InfinitePlace.Completion.extensionEmbedding w x = y w := fun w =>
      InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex
        (IsTotallyComplex.isComplex (K := F) w) (y w)
    choose x hx using h
    exact ⟨x, funext hx⟩
  have hd : DenseRange (Ψ ∘ algebraMap F (InfiniteAdeleRing F)) :=
    hs.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap F) hc
  have ho : IsOpen (Set.pi Set.univ fun w => Metric.ball (c₀ w) (e w)) :=
    isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
  obtain ⟨c, hc'⟩ := hd.exists_mem_open ho ⟨c₀, fun w _ => Metric.mem_ball_self (he w)⟩
  refine ⟨c, fun w => ?_⟩
  have := hc' w (Set.mem_univ _)
  rw [Metric.mem_ball, dist_eq_norm] at this
  simpa [Ψ] using this

def gw (δ : GL RankFourIndex F) (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ :=
  ga (w.embedding (δ.val i1 i1)) (w.embedding (δ.val i1 i3)) (w.embedding (δ.val i3 i1))
    (w.embedding (δ.val i3 i3)) (z w)

def blk (δ : GL RankFourIndex F) : F × F × F × F := (δ.val i1 i1, δ.val i1 i3, δ.val i3 i1, δ.val i3 i3)

def gx (x : F × F × F × F) (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ :=
  ga (w.embedding x.1) (w.embedding x.2.1) (w.embedding x.2.2.1) (w.embedding x.2.2.2) (z w)

theorem gw_eq_gx_blk (δ : GL RankFourIndex F) (z) (w : InfinitePlace F) : gw δ z w = gx (blk δ) z w := rfl

theorem blk_fin {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {z : InfinitePlace F → ℂ} (hz : ∀ w, (z w).re < 0) :
    {x : F × F × F × F | ∃ δ ∈ Γ, (∀ i, i ≠ i0 → δ.val i i0 = 0) ∧ x = blk δ ∧
      ∀ w, ‖gw δ z w‖ ≤ 1}.Finite := by
  obtain ⟨E, hE, hint⟩ := den_group hA
  have hEF : (E : F) ≠ 0 := by simpa using hE
  choose B hB0 hB using fun w => ent_bd (hz w)
  set B₁ : ℝ := ∑ w, B w
  set B' : ℝ := (∑ w : InfinitePlace F, w (E : F)) * B₁
  have hX := Embeddings.finite_of_norm_le F ℂ B'
  set X := {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B'}
  have hP := hX.prod (hX.prod (hX.prod hX))
  have hinj : Function.Injective fun x : F × F × F × F =>
      ((E : F) * x.1, (E : F) * x.2.1, (E : F) * x.2.2.1, (E : F) * x.2.2.2) := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq, mul_right_inj' hEF] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  have hbd : ∀ (w : InfinitePlace F) (y : F), ‖w.embedding y‖ ≤ B w → ∀ φ : F →+* ℂ,
      InfinitePlace.mk φ = w → ‖φ ((E : F) * y)‖ ≤ B' := by
    intro w y hy φ hφ
    have h1 : ‖φ y‖ ≤ B₁ := by
      have : ‖φ y‖ = ‖w.embedding y‖ := by
        rw [← hφ, InfinitePlace.norm_embedding_eq]; rfl
      rw [this]
      exact hy.trans (Finset.single_le_sum (f := B) (fun w _ => hB0 w) (Finset.mem_univ w))
    rw [map_mul, norm_mul, ← InfinitePlace.apply]
    refine mul_le_mul ?_ h1 (norm_nonneg _) (Finset.sum_nonneg fun w _ => by positivity)
    exact Finset.single_le_sum (f := fun w : InfinitePlace F => w (E : F)) (fun w _ => by positivity) (Finset.mem_univ _)
  refine (hP.preimage hinj.injOn).subset ?_
  rintro _ ⟨δ, hδ, hc, rfl, hg⟩
  obtain ⟨-, hU⟩ := block_F (hA.uni δ hδ) hc
  have hall := fun w => hB w _ _ _ _ (hU w) (hg w)
  have hmem : ∀ (i j : RankFourIndex), (∀ w : InfinitePlace F, ‖w.embedding (δ.val i j)‖ ≤ B w) →
      (E : F) * δ.val i j ∈ X := fun i j h => ⟨hint δ hδ i j, fun φ => hbd _ _ (h _) φ rfl⟩
  exact ⟨hmem _ _ fun w => (hall w).1, hmem _ _ fun w => (hall w).2.1, hmem _ _ fun w => (hall w).2.2.1,
    hmem _ _ fun w => (hall w).2.2.2⟩

theorem fin_pos {X ι : Type} (f : X → ι → ℝ) (T : Set X) (hT : T.Finite)
    (hp : ∀ x ∈ T, ∃ i, 0 < f x i) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ T, ∃ i, η ≤ f x i := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨η, h0, h1⟩ := ih fun x hx => hp x (Set.mem_insert_of_mem _ hx)
    obtain ⟨i, hi⟩ := hp a (Set.mem_insert _ _)
    refine ⟨min η (f a i), lt_min h0 hi, fun x hx => ?_⟩
    rcases Set.mem_insert_iff.1 hx with rfl | hx
    · exact ⟨i, min_le_right _ _⟩
    · obtain ⟨j, hj⟩ := h1 x hx
      exact ⟨j, (min_le_left _ _).trans hj⟩

theorem exists_eta {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {z : InfinitePlace F → ℂ} (hz : ∀ w, (z w).re < 0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ δ ∈ Γ, (∀ i, i ≠ i0 → δ.val i i0 = 0) → (∃ w, gw δ z w ≠ 0) →
      ∃ w, η ≤ ‖gw δ z w‖ := by
  set T := {x : F × F × F × F | (∃ δ ∈ Γ, (∀ i, i ≠ i0 → δ.val i i0 = 0) ∧ x = blk δ ∧
      ∀ w, ‖gw δ z w‖ ≤ 1) ∧ ∃ w, gx x z w ≠ 0} with hT
  have hfin : T.Finite := (blk_fin hA hz).subset fun x hx => hx.1
  obtain ⟨η, h0, h1⟩ := fin_pos (fun x w => ‖gx x z w‖) T hfin fun x hx => by
    obtain ⟨w, hw⟩ := hx.2
    exact ⟨w, norm_pos_iff.2 hw⟩
  refine ⟨min η 1, lt_min h0 one_pos, min_le_right _ _, fun δ hδ hc hm => ?_⟩
  by_cases hb : ∀ w, ‖gw δ z w‖ ≤ 1
  · obtain ⟨w, hw⟩ := h1 (blk δ) ⟨⟨δ, hδ, hc, rfl, hb⟩, hm⟩
    exact ⟨w, (min_le_left _ _).trans hw⟩
  · push Not at hb
    obtain ⟨w, hw⟩ := hb
    exact ⟨w, (min_le_right _ _).trans hw.le⟩

theorem key {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {z : InfinitePlace F → ℂ} (hz : ∀ w, (z w).re < 0) :
    ∃ c : F, (∀ w : InfinitePlace F, 0 < (w.embedding c).re) ∧ ∀ δ ∈ Γ, (∀ i, i ≠ i0 → δ.val i i0 = 0) →
      (δ.val i1 i1 = 1 ∧ δ.val i1 i3 = 0 ∧ δ.val i3 i1 = 0 ∧ δ.val i3 i3 = 1) ∨
      ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding c) 1‖ <
        ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
          (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1)‖ := by
  obtain ⟨η, h0, h1, hη⟩ := exists_eta hA hz
  obtain ⟨ε, e0, e1, e2⟩ := exists_eps (Fintype.card (InfinitePlace F)) (θ := η / 2) (η := η / 8)
    (by positivity) (by positivity)
  have hr : ∀ w, 0 < ‖rr (z w)‖ := fun w => norm_pos_iff.2 (rr_ne_zero_of_re_neg (hz w))
  obtain ⟨c, hc⟩ := exists_approx (fun w => -conj (z w)) (fun w => ε * ‖rr (z w)‖)
    fun w => mul_pos e0 (hr w)
  have ht : ∀ w : InfinitePlace F, ‖tc (w.embedding c) (z w)‖ ≤ ε := by
    intro w
    have : tc (w.embedding c) (z w) = -((w.embedding c - -conj (z w)) / rr (z w)) := by
      simp only [tc, gz]; ring
    rw [this, norm_neg, norm_div, div_le_iff₀ (hr w)]
    exact (hc w).le
  refine ⟨c, fun w => ?_, fun δ hδ hcol => ?_⟩
  · have hrne := rr_ne_zero_of_re_neg (hz w)
    have e3 : w.embedding c = -conj (z w) - rr (z w) * tc (w.embedding c) (z w) := by
      simp only [tc, gz]; field_simp; ring
    have e4 : (rr (z w)).re = -2 * (z w).re ∧ (rr (z w)).im = 0 := by
      simp [rr]; ring
    have e5 : (w.embedding c).re = (rr (z w)).re * (1 / 2 - (tc (w.embedding c) (z w)).re) := by
      have := congrArg Complex.re e3
      simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.mul_re, e4.2, zero_mul, sub_zero] at this
      rw [this, e4.1]; ring
    rw [e5]
    have h2 := (Complex.re_le_norm _).trans (ht w)
    have h3 : 0 < (rr (z w)).re := by rw [e4.1]; linarith [hz w]
    have : ε ≤ 1 / 8 := by linarith
    exact mul_pos h3 (by linarith)
  by_cases hm : ∃ w, gw δ z w ≠ 0
  · right
    obtain ⟨-, hU⟩ := block_F (hA.uni δ hδ) hcol
    obtain ⟨w₀, hw₀⟩ := hη δ hδ hcol hm
    set cw : InfinitePlace F → ℂ := fun w => w.embedding c with hcw
    have he8 : ε ≤ 1 / 8 := by linarith
    have hlow := y_low (ε := ε) (hU w₀) (hz w₀) (ht w₀) (by linarith)
    have hκ := norm_nonneg (gw δ z w₀)
    have hY : η / 2 ≤ ‖gz (z w₀) (w₀.embedding (δ.val i1 i1) * w₀.embedding c + w₀.embedding (δ.val i1 i3) * 1)
        (w₀.embedding (δ.val i3 i1) * w₀.embedding c + w₀.embedding (δ.val i3 i3) * 1) / rr (z w₀)‖ := by
      refine le_trans ?_ hlow
      change η / 2 ≤ (1 - ε) * ‖gw δ z w₀‖ - ε * (1 + ‖gw δ z w₀‖)
      nlinarith
    have hg := prod_gt
      (fun w : InfinitePlace F => ‖fz (z w) (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
        (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1) / rr (z w)‖ ^ 2)
      (fun w => ‖sc (w.embedding c) (z w)‖ ^ 2)
      (fun w => ‖gz (z w) (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
        (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1) / rr (z w)‖)
      ε (η / 2) (by linarith) e0.le (fun w => size_low (hU w) (hz w) (ht w) (by linarith))
      (fun w => by positivity) (fun w => s_up (hz w) (ht w)) (by positivity) (fun w => norm_nonneg _) w₀ hY e2
    simp only [sc, norm_div, div_pow, Finset.prod_div_distrib] at hg
    have hR : 0 < ∏ w : InfinitePlace F, ‖rr (z w)‖ ^ 2 := Finset.prod_pos fun w _ => by have := hr w; positivity
    rw [div_lt_div_iff_of_pos_right hR, Finset.prod_pow, Finset.prod_pow] at hg
    exact lt_of_pow_lt_pow_left₀ 2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hg
  · left
    push Not at hm
    exact free_blk hA hδ hcol hz hm

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryOneOnePlace
open MajorantStandardSequence MajorantFiniteness EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def xv (c : F) : RankFourIndex → F := fun i => if i = i1 then c else if i = i3 then 1 else 0

theorem xv_apply_zero (c : F) : xv c i0 = 0 := by simp [xv]
theorem xv_apply_one (c : F) : xv c i1 = c := by simp [xv]
theorem xv_apply_two (c : F) : xv c i2 = 0 := by simp [xv]
theorem xv_apply_three (c : F) : xv c i3 = 1 := by simp [xv]

def L0 (c : F) : Matrix RankFourIndex (Fin 2) F :=
  Matrix.of fun i j => if j = 0 then (Pi.single i0 1 : RankFourIndex → F) i else xv c i

theorem L0_mv (c : F) (κ : Fin 2 → F) :
    L0 c *ᵥ κ = κ 0 • (Pi.single i0 1 : RankFourIndex → F) + κ 1 • xv c := by
  funext i
  simp [L0, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem L0_ent (A : Matrix RankFourIndex RankFourIndex F) (c : F) (i : RankFourIndex) :
    (A * L0 c) i 0 = A i i0 ∧ (A * L0 c) i 1 = A i i1 * c + A i i3 := by
  constructor
  · simp only [Matrix.mul_apply, sum_rankFourIndex, L0, of_apply, if_true]
    simp [Pi.single_apply]
  · have h : (1 : Fin 2) ≠ 0 := by simp
    simp only [Matrix.mul_apply, sum_rankFourIndex, L0, of_apply, if_neg h, xv_apply_zero, xv_apply_one, xv_apply_two, xv_apply_three]
    ring

theorem gram_splitForm_apply (M : Matrix RankFourIndex (Fin 2) ℂ) (a b : Fin 2) : (Mᴴ * Sfm ℂ * M) a b =
    conj (M i0 a) * M i2 b + conj (M i1 a) * M i3 b + conj (M i2 a) * M i0 b + conj (M i3 a) * M i1 b := by
  simp only [Matrix.mul_apply, sum_rankFourIndex, conjTranspose_apply, Sfm, fromBlocks, of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply, i0, i1, i2, i3]
  simp
  ring

theorem form4F (M : Matrix RankFourIndex (Fin 2) F) (a b : Fin 2) : ((M.map (cmConj F))ᵀ * Sfm F * M) a b =
    cmConj F (M i0 a) * M i2 b + cmConj F (M i1 a) * M i3 b + cmConj F (M i2 a) * M i0 b +
      cmConj F (M i3 a) * M i1 b := by
  simp only [Matrix.mul_apply, sum_rankFourIndex, transpose_apply, map_apply, Sfm, fromBlocks, of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply, i0, i1, i2, i3]
  simp
  ring

theorem L0_e (c : F) : L0 c i0 0 = 1 ∧ L0 c i1 0 = 0 ∧ L0 c i2 0 = 0 ∧ L0 c i3 0 = 0 ∧
    L0 c i0 1 = 0 ∧ L0 c i1 1 = c ∧ L0 c i2 1 = 0 ∧ L0 c i3 1 = 1 := by
  simp [L0, xv, Pi.single_apply]

theorem emb_conj (w : InfinitePlace F) (c : F) : w.embedding (cmConj F c) = conj (w.embedding c) := by
  simp [cmConj, IsCMField.complexEmbedding_complexConj]

theorem L0_place (c : F) (w : InfinitePlace F) :
    ((L0 c).map w.embedding)ᴴ * Sfm ℂ * (L0 c).map w.embedding =
      diagonal fun j : Fin 2 => if j = 0 then (0 : ℂ) else (((2 * (w.embedding c).re : ℝ)) : ℂ) := by
  have e : (((2 * (w.embedding c).re : ℝ)) : ℂ) = conj (w.embedding c) + w.embedding c := by
    rw [add_comm, Complex.add_conj]
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := L0_e c
  ext a b
  rw [e, gram_splitForm_apply]
  fin_cases a <;> fin_cases b <;> simp [a0, a1, a2, a3, b0, b1, b2, b3]

theorem L0_form (c : F) : ((L0 c).map (cmConj F))ᵀ * Sfm F * L0 c =
    diagonal fun j : Fin 2 => if j = 0 then (0 : F) else cmConj F c + c := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := L0_e c
  ext a b
  rw [form4F]
  fin_cases a <;> fin_cases b <;> simp [a0, a1, a2, a3, b0, b1, b2, b3]

theorem L0_semi {c : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re) : IsSemi (L0 c) := by
  refine ⟨fun κ κ' h => ?_, fun w => ?_⟩
  · have h' : L0 c *ᵥ κ = L0 c *ᵥ κ' := h
    rw [L0_mv, L0_mv] at h'
    have h3 := congrFun h' i3
    have h0 := congrFun h' i0
    simp only [Pi.add_apply, Pi.smul_apply, xv_apply_three, xv_apply_zero, smul_eq_mul, mul_one, mul_zero, add_zero] at h3 h0
    have e3 : κ 1 = κ' 1 := by simpa [Pi.single_apply] using h3
    have e0 : κ 0 = κ' 0 := by simpa [Pi.single_apply] using h0
    funext j
    fin_cases j
    · exact e0
    · exact e3
  · rw [L0_place]
    refine PosSemidef.diagonal fun j => ?_
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false, Pi.zero_apply]
      exact Complex.zero_le_real.2 (by have := hc w; positivity)

theorem conj_add_ne {c : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re) : cmConj F c + c ≠ 0 := by
  intro h
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h1 := congrArg w.embedding h
  rw [map_add, emb_conj, map_zero] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h2
  linarith [hc w]

theorem rad_L0 {c : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re) {g : GL RankFourIndex F} (hg : IsUni g) :
    planeRadical₂ (g.val * L0 c) = cuspSubspace₂ g true := by
  have hf : (((g.val * L0 c).map (cmConj F))ᵀ * Sfm F * (g.val * L0 c)) =
      ((L0 c).map (cmConj F))ᵀ * Sfm F * L0 c := by
    have hg' : (g.val.map (cmConj F))ᵀ * Sfm F * g.val = Sfm F := hg
    rw [Matrix.map_mul, transpose_mul]
    calc ((L0 c).map (cmConj F))ᵀ * (g.val.map (cmConj F))ᵀ * Sfm F * (g.val * L0 c) =
        ((L0 c).map (cmConj F))ᵀ * ((g.val.map (cmConj F))ᵀ * Sfm F * g.val) * L0 c := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg']
  rw [planeRadical₂, hf, L0_form, cuspSubspace₂, Matrix.mulVecLin_mul, Submodule.map_comp]
  congr 1
  have hd := conj_add_ne hc
  ext v
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    have h1 : κ 1 = 0 := by
      have := congrFun (LinearMap.mem_ker.1 hκ) 1
      simp only [mulVecLin_apply, mulVec_diagonal, Pi.zero_apply] at this
      simpa [hd] using this
    simp only [mulVecLin_apply, L0_mv, h1, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro hv
    have hv' : v ∈ Submodule.span F {(Pi.single (Sum.inl 0) 1 : RankFourIndex → F)} := by simpa [standardIsotropicSubspace₂] using hv
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv'
    refine ⟨![s, 0], ?_, ?_⟩
    · apply LinearMap.mem_ker.2
      funext j
      fin_cases j <;> simp [mulVec_diagonal]
    · simp [L0_mv]

theorem pair_blk {δ : Matrix RankFourIndex RankFourIndex F} (c : F) (hc : ∀ i, i ≠ i0 → δ i i0 = 0)
    (hr : ∀ k, k ≠ i2 → δ i2 k = 0) (ζ : PlacewiseMatrixTwo F) :
    planeFramePairing₂ (δ * L0 c) (standardFrame₂ ζ) = prodEmbeddings (δ i0 i0) * ∏ w : InfinitePlace F, fz (ζ w 1 1)
      (w.embedding (δ i1 i1) * w.embedding c + w.embedding (δ i1 i3) * 1)
      (w.embedding (δ i3 i1) * w.embedding c + w.embedding (δ i3 i3) * 1) := by
  simp only [planeFramePairing₂, prodEmbeddings, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  set M := (δ * L0 c).map w.embedding with hM
  have e : fromCols M (standardFrame₂ ζ w) = fromBlocks (Matrix.of fun i j => M (Sum.inl i) j) (ζ w)
      (Matrix.of fun i j => M (Sum.inr i) j) 1 := by
    ext (i | i) (j | j) <;> simp [standardFrame₂, fromCols, fromBlocks, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]
  have m0 : ∀ i, M i 0 = w.embedding (δ i i0) := fun i => by
    show w.embedding ((δ * L0 c) i 0) = _
    rw [(L0_ent δ c i).1]
  have m1 : ∀ i, M i 1 = w.embedding (δ i i1) * w.embedding c + w.embedding (δ i i3) * 1 := fun i => by
    show w.embedding ((δ * L0 c) i 1) = _
    rw [(L0_ent δ c i).2]; simp
  have c1 : M i1 0 = 0 := by rw [m0, hc i1 (by simp), map_zero]
  have c2 : M i2 0 = 0 := by rw [m0, hc i2 (by simp), map_zero]
  have c3 : M i3 0 = 0 := by rw [m0, hc i3 (by simp), map_zero]
  have c4 : M i2 1 = 0 := by rw [m1, hr i1 (by simp), hr i3 (by simp)]; simp
  rw [e, det_fromBlocks_one₂₂, det_fin_two]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply]
  change (M i0 0 - (ζ w 0 0 * M i2 0 + ζ w 0 1 * M i3 0)) * (M i1 1 - (ζ w 1 0 * M i2 1 + ζ w 1 1 * M i3 1)) -
    (M i0 1 - (ζ w 0 0 * M i2 1 + ζ w 0 1 * M i3 1)) * (M i1 0 - (ζ w 1 0 * M i2 0 + ζ w 1 1 * M i3 0)) = _
  rw [c1, c2, c3, c4, m0 i0, m1 i1, m1 i3]
  simp only [fz]
  ring

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryOneOnePlace
open MajorantStandardSequence MajorantFiniteness EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def qf (y : RankFourIndex → ℂ) : ℂ :=
  conj (y i0) * y i2 + conj (y i1) * y i3 + conj (y i2) * y i0 + conj (y i3) * y i1

theorem qf_eq_star_dotProduct_mulVec (y : RankFourIndex → ℂ) : qf y = star y ⬝ᵥ (Sfm ℂ *ᵥ y) := by
  simp only [qf, dotProduct, mulVec, sum_rankFourIndex, Pi.star_apply, Sfm, fromBlocks, of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply, i0, i1, i2, i3]
  simp
  ring

theorem quadForm_mulVec_unitary {D : Matrix RankFourIndex RankFourIndex ℂ} (hD : Dᴴ * Sfm ℂ * D = Sfm ℂ) (y : RankFourIndex → ℂ) : qf (D *ᵥ y) = qf y := by
  rw [qf_eq_star_dotProduct_mulVec, qf_eq_star_dotProduct_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hD]

abbrev e0v (F : Type) [Field F] : RankFourIndex → F := Pi.single i0 1

theorem qf_embV_smul_e0v_add_smul_xv (w : InfinitePlace F) (κ₀ κ₁ c : F) : qf (embedVector₂ w (κ₀ • e0v F + κ₁ • xv c)) =
    conj (w.embedding κ₁) * w.embedding κ₁ * (conj (w.embedding c) + w.embedding c) := by
  simp [qf, embedVector₂, xv_apply_zero, xv_apply_one, xv_apply_two, xv_apply_three, Pi.single_apply]
  ring

theorem qf_embV_mulVec_of_isUni {δ : GL RankFourIndex F} (hu : IsUni δ) (w : InfinitePlace F) (v : RankFourIndex → F) :
    qf (embedVector₂ w (δ.val *ᵥ v)) = qf (embedVector₂ w v) := by
  rw [embedVector_mulVec, quadForm_mulVec_unitary (MajorantFiniteness.uni_place hu w)]

theorem null_x {c κ₀ κ₁ : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re) (w : InfinitePlace F)
    (h : qf (embedVector₂ w (κ₀ • e0v F + κ₁ • xv c)) = 0) : κ₁ = 0 := by
  rw [qf_embV_smul_e0v_add_smul_xv, add_comm, Complex.add_conj] at h
  have h2 : ((2 * (w.embedding c).re : ℝ) : ℂ) ≠ 0 := by
    have := hc w
    exact_mod_cast (by positivity : 2 * (w.embedding c).re ≠ 0)
  have h3 := (mul_eq_zero.1 h).resolve_right h2
  have h4 : w.embedding κ₁ = 0 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · simpa using h5
    · exact h5
  simpa using h4

theorem qf_embV_smul_e0v (w : InfinitePlace F) (t : F) : qf (embedVector₂ w (t • e0v F)) = 0 := by
  simp [qf, embedVector₂, Pi.single_apply]

theorem col_e0 {δ : GL RankFourIndex F} (i : RankFourIndex) : (δ.val *ᵥ e0v F) i = δ.val i i0 := by
  simp [mulVec_single_one]

theorem col_of_mem {δ : GL RankFourIndex F} (hu : IsUni δ) {c : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re)
    {κ : Fin 2 → F} (h : δ.val *ᵥ (L0 c *ᵥ κ) = e0v F) : ∀ i, i ≠ i0 → δ.val i i0 = 0 := by
  rw [L0_mv] at h
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h1 : κ 1 = 0 := by
    refine null_x (κ₀ := κ 0) hc w ?_
    rw [← qf_embV_mulVec_of_isUni hu, h]
    simpa using qf_embV_smul_e0v w 1
  rw [h1, zero_smul, add_zero, mulVec_smul] at h
  have h2 : ∀ i, κ 0 * δ.val i i0 = e0v F i := fun i => by
    have := congrFun h i
    rwa [Pi.smul_apply, col_e0, smul_eq_mul] at this
  have h3 : κ 0 ≠ 0 := by
    intro h0
    have := h2 i0
    simp [h0] at this
  intro i hi
  have := h2 i
  simp only [e0v, Pi.single_apply, if_neg hi] at this
  exact (mul_eq_zero.1 this).resolve_left h3

theorem col_of_img {δ : GL RankFourIndex F} (hu : IsUni δ) {c : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re)
    {κ : Fin 2 → F} (h : δ.val *ᵥ e0v F = L0 c *ᵥ κ) : ∀ i, i ≠ i0 → δ.val i i0 = 0 := by
  rw [L0_mv] at h
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h1 : κ 1 = 0 := by
    refine null_x (κ₀ := κ 0) hc w ?_
    rw [← h, qf_embV_mulVec_of_isUni hu]
    simpa using qf_embV_smul_e0v w 1
  rw [h1, zero_smul, add_zero] at h
  intro i hi
  rw [← col_e0, h]
  simp [Pi.single_apply, hi]

theorem mulVec_xv_apply (A : Matrix RankFourIndex RankFourIndex F) (c : F) (i : RankFourIndex) : (A *ᵥ xv c) i = A i i1 * c + A i i3 := by
  rw [mv_coord, xv_apply_zero, xv_apply_one, xv_apply_two, xv_apply_three]; ring

theorem xv_eq_zero_smul_add_one_smul {c : F} (w : InfinitePlace F) : xv c = (0 : F) • e0v F + (1 : F) • xv c := by simp

theorem nrm_stab {δ : GL RankFourIndex F} (hu : IsUni δ) {c : F} (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re)
    {κ : Fin 2 → F} (h : δ.val *ᵥ xv c = L0 c *ᵥ κ) (z : InfinitePlace F → ℂ) :
    ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
      (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1)‖ =
    ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding c) 1‖ := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have hx := h
  rw [L0_mv] at hx
  have h1 : δ.val i1 i1 * c + δ.val i1 i3 = κ 1 * c := by
    rw [← mulVec_xv_apply, hx]; simp [xv_apply_one, Pi.single_apply]
  have h3 : δ.val i3 i1 * c + δ.val i3 i3 = κ 1 := by
    rw [← mulVec_xv_apply, hx]; simp [xv_apply_three, Pi.single_apply]
  have e1 := congrArg w.embedding h1
  have e3 := congrArg w.embedding h3
  simp only [map_add, map_mul] at e1 e3
  have hq : conj (w.embedding (κ 1)) * w.embedding (κ 1) = 1 := by
    have q1 := qf_embV_mulVec_of_isUni hu w (xv c)
    rw [hx, qf_embV_smul_e0v_add_smul_xv, xv_eq_zero_smul_add_one_smul (c := c) w, qf_embV_smul_e0v_add_smul_xv] at q1
    have hd : conj (w.embedding c) + w.embedding c ≠ 0 := by
      rw [← emb_conj, ← map_add]
      exact (map_ne_zero _).2 (conj_add_ne hc)
    simp only [map_one, mul_one, one_mul, map_zero] at q1
    exact mul_right_cancel₀ hd (by simpa using q1)
  have hn : ‖w.embedding (κ 1)‖ = 1 := by
    rw [mul_conj_norm] at hq
    have : ‖w.embedding (κ 1)‖ ^ 2 = 1 ^ 2 := by
      rw [one_pow]; exact_mod_cast hq
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num)).1 this
  have e : fz (z w) (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
      (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1) =
      w.embedding (κ 1) * fz (z w) (w.embedding c) 1 := by
    simp only [fz, mul_one]
    rw [e1, e3]; ring
  rw [e, norm_mul, hn, one_mul]

theorem fz_ne {a b c d z c₀ : ℂ} (h : UnitaryOneOne a b c d) (hz : z.re < 0) (hc : 0 < c₀.re) :
    fz z (a * c₀ + b * 1) (c * c₀ + d * 1) ≠ 0 := by
  intro h0
  have e := polar z (a * c₀ + b * 1) (c * c₀ + d * 1) (a * c₀ + b * 1) (c * c₀ + d * 1)
  rw [hp_act h, h0, mul_zero, zero_sub, mul_conj_norm] at e
  have e1 : hp c₀ 1 c₀ 1 = ((2 * c₀.re : ℝ) : ℂ) := by
    simp only [hp, map_one, mul_one, one_mul]
    rw [add_comm, Complex.add_conj]
  have e2 : rr z = ((-2 * z.re : ℝ) : ℂ) := by
    simp only [rr]
    rw [Complex.add_conj]; push_cast; ring
  rw [e1, e2] at e
  have e3 : -‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1)‖ ^ 2 = (-2 * z.re) * (2 * c₀.re) := by
    exact_mod_cast e
  have : 0 < (-2 * z.re) * (2 * c₀.re) := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg ‖gz z (a * c₀ + b * 1) (c * c₀ + d * 1)‖]

theorem lim_pair {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {δ : GL RankFourIndex F} (hδ : δ ∈ Γ) (hcol : ∀ i, i ≠ i0 → δ.val i i0 = 0) {c : F}
    (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re) {ζ : ℕ → PlacewiseMatrixTwo F} {z : InfinitePlace F → ℂ}
    (hs : IsKlingenStandardSeq ζ z) : ∃ b : ℂ, b ≠ 0 ∧
      Tendsto (fun m => planeFramePairing₂ (δ.val * L0 c) (standardFrame₂ (ζ m))) atTop (𝓝 b) ∧
      ‖b‖ = ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
      (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1)‖ := by
  obtain ⟨hrow, hU⟩ := block_F (hA.uni δ hδ) hcol
  have hun := u_norm hA hδ hcol
  have hN : ‖prodEmbeddings (δ.val i0 i0)‖ = 1 := by
    rw [prodEmbeddings, norm_prod]; exact hun
  refine ⟨prodEmbeddings (δ.val i0 i0) * ∏ w : InfinitePlace F, fz (z w)
      (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
      (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1), ?_, ?_, ?_⟩
  · refine mul_ne_zero (fun h0 => by rw [h0, norm_zero] at hN; exact zero_ne_one hN) ?_
    exact Finset.prod_ne_zero_iff.2 fun w _ => fz_ne (hU w) (hs.neg w) (hc w)
  · simp only [pair_blk c hcol hrow]
    refine Tendsto.const_mul _ (tendsto_finset_prod _ fun w _ => ?_)
    simp only [fz]
    exact tendsto_const_nhds.sub ((hs.lim w).const_mul _)
  · rw [norm_mul, hN, one_mul, norm_prod]

end UniformisedCompactification.UnitaryOneOnePlace
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryOneOnePlace
open MajorantStandardSequence MajorantFiniteness EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem rankFourIndex_cases {P : RankFourIndex → Prop} (h0 : P i0) (h1 : P i1) (h2 : P i2) (h3 : P i3) (i : RankFourIndex) : P i := by
  rcases i with i | i <;> fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem span_blk {δ : GL RankFourIndex F} (hcol : ∀ i, i ≠ i0 → δ.val i i0 = 0) (hrow : ∀ k, k ≠ i2 → δ.val i2 k = 0)
    (c : F) (hb : δ.val i1 i1 = 1 ∧ δ.val i1 i3 = 0 ∧ δ.val i3 i1 = 0 ∧ δ.val i3 i3 = 1) (κ : Fin 2 → F) :
    ∃ κ' : Fin 2 → F, δ.val *ᵥ (L0 c *ᵥ κ) = L0 c *ᵥ κ' := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have e0 : δ.val *ᵥ e0v F = δ.val i0 i0 • e0v F := by
    funext i
    rw [col_e0]
    by_cases hi : i = i0
    · simp [hi]
    · simp [hcol i hi, Pi.single_apply, hi]
  have ex : δ.val *ᵥ xv c = (δ.val *ᵥ xv c) i0 • e0v F + xv c := by
    funext i
    refine rankFourIndex_cases (P := fun i => (δ.val *ᵥ xv c) i = ((δ.val *ᵥ xv c) i0 • e0v F + xv c) i) ?_ ?_ ?_ ?_ i
    · simp [Pi.single_apply, xv_apply_zero]
    · rw [mulVec_xv_apply, b1, b2]; simp [Pi.single_apply, xv_apply_one]
    · rw [mulVec_xv_apply, hrow i1 (by simp), hrow i3 (by simp)]; simp [Pi.single_apply, xv_apply_two]
    · rw [mulVec_xv_apply, b3, b4]; simp [Pi.single_apply, xv_apply_three]
  refine ⟨![κ 0 * δ.val i0 i0 + κ 1 * (δ.val *ᵥ xv c) i0, κ 1], ?_⟩
  rw [L0_mv, L0_mv, mulVec_add, mulVec_smul, mulVec_smul, e0]
  nth_rewrite 1 [ex]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, add_smul, smul_smul]
  abel

theorem pair_conj (g γ : GL RankFourIndex F) (c : F) (Z : Frame₃ F) :
    planeFramePairing₂ (γ.val * (g.val * L0 c)) (actF g.val Z) = prodEmbeddings g.val.det * planeFramePairing₂ ((g⁻¹ * γ * g).val * L0 c) Z := by
  have e : γ.val * (g.val * L0 c) = g.val * ((g⁻¹ * γ * g).val * L0 c) := by
    simp only [Units.val_mul, ← Matrix.mul_assoc]
    rw [← Units.val_mul g, mul_inv_cancel]; simp
  rw [e, pair_act]

theorem conj_mv (g γ : GL RankFourIndex F) (M : Matrix RankFourIndex (Fin 2) F) (κ : Fin 2 → F) :
    (g⁻¹ * γ * g).val *ᵥ (M *ᵥ κ) = g⁻¹.val *ᵥ ((γ.val * (g.val * M)) *ᵥ κ) := by
  simp only [Units.val_mul, mulVec_mulVec, Matrix.mul_assoc]

theorem cusp_col {g γ : GL RankFourIndex F} (hδ : IsUni (g⁻¹ * γ * g)) {c : F}
    (hc : ∀ w : InfinitePlace F, 0 < (w.embedding c).re)
    (h : cuspSubspace₂ g true ≤ spanL (γ.val * (g.val * L0 c))) :
    ∀ i, i ≠ i0 → (g⁻¹ * γ * g).val i i0 = 0 := by
  have hm : g.val *ᵥ e0v F ∈ cuspSubspace₂ g true :=
    Submodule.mem_map_of_mem (f := g.val.mulVecLin) (Submodule.subset_span (by simp))
  obtain ⟨κ, hκ⟩ := h hm
  simp only [mulVecLin_apply] at hκ
  refine col_of_mem hδ hc (κ := κ) ?_
  rw [conj_mv, hκ, mv_cancel']

theorem stab_mem {Γ : Subgroup (GL RankFourIndex F)} {s : Γ} {g : GL RankFourIndex F} {c : F}
    (hs : s ∈ subspaceStabilizer Γ (spanL (g.val * L0 c))) (κ : Fin 2 → F) :
    ∃ κ' : Fin 2 → F, (g⁻¹ * s.1 * g).val *ᵥ (L0 c *ᵥ κ) = L0 c *ᵥ κ' := by
  have h1 : (g.val * L0 c) *ᵥ κ ∈ spanL (g.val * L0 c) := ⟨κ, rfl⟩
  obtain ⟨κ', hκ'⟩ := (hs _).2 h1
  simp only [mulVecLin_apply] at hκ'
  refine ⟨κ', ?_⟩
  have e1 : (s.1.val * (g.val * L0 c)) *ᵥ κ = s.1.val *ᵥ ((g.val * L0 c) *ᵥ κ) := (mulVec_mulVec _ _ _).symm
  have e2 : (g.val * L0 c) *ᵥ κ' = g.val *ᵥ (L0 c *ᵥ κ') := (mulVec_mulVec _ _ _).symm
  rw [conj_mv, e1, ← hκ', e2, mv_cancel']

theorem stab_of_blk {Γ : Subgroup (GL RankFourIndex F)} {s : Γ} {g : GL RankFourIndex F} {c : F}
    (h : ∀ κ : Fin 2 → F, ∃ κ' : Fin 2 → F, (g⁻¹ * s.1 * g).val *ᵥ (L0 c *ᵥ κ) = L0 c *ᵥ κ') :
    s ∈ subspaceStabilizer Γ (spanL (g.val * L0 c)) := by
  set W := spanL (g.val * L0 c) with hW
  have hle : W.map s.1.val.mulVecLin ≤ W := by
    rintro _ ⟨_, ⟨κ, rfl⟩, rfl⟩
    obtain ⟨κ', hκ'⟩ := h κ
    refine ⟨κ', ?_⟩
    simp only [mulVecLin_apply] at hκ' ⊢
    rw [conj_mv] at hκ'
    have e2 : (g.val * L0 c) *ᵥ κ' = g.val *ᵥ (L0 c *ᵥ κ') := (mulVec_mulVec _ _ _).symm
    rw [e2, ← hκ', mv_cancel, mulVec_mulVec]
  let e : (RankFourIndex → F) ≃ₗ[F] (RankFourIndex → F) := LinearEquiv.ofLinear s.1.val.mulVecLin s.1⁻¹.val.mulVecLin
    (LinearMap.ext fun v => by simpa using mv_cancel s.1 v)
    (LinearMap.ext fun v => by simpa using mv_cancel' s.1 v)
  have hfr : Module.finrank F W ≤ Module.finrank F (W.map s.1.val.mulVecLin) :=
    (LinearEquiv.finrank_map_eq e W).symm.le
  have heq := Submodule.eq_of_le_of_finrank_le hle hfr
  show ∀ v, s.1.val *ᵥ v ∈ W ↔ v ∈ W
  exact stab_of_map s.1 heq.symm

end UniformisedCompactification.UnitaryOneOnePlace

namespace UniformisedCompactification.EisensteinNonvanishing
open UnitaryOneOnePlace in
theorem klingenDominantTerm_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : KlingenDominantTerm F := by
  intro Γ Λ n hA g hg ζ z hs
  have hA' := arithmetic_conjugate hA hg
  obtain ⟨c, hc, hkey⟩ := key hA' hs.neg
  have hL : IsSemi (g.val * L0 c) := semi_act (L0_semi hc) hg
  refine ⟨g.val * L0 c, hL, rad_L0 hc hg,
    (QuotientGroup.mk 1 : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * L0 c))), fun t ht => ?_⟩
  have hK : prodEmbeddings g.val.det ≠ 0 := prodEmbeddings_ne g
  have hK0 : 0 < ‖prodEmbeddings g.val.det‖ := norm_pos_iff.2 hK
  have hdq : ∀ s : Γ, g⁻¹ * s.1 * g ∈ cjG g Γ := fun s => conj_mem_conjugateSubgroup s.2
  have huq : ∀ s : Γ, IsUni (g⁻¹ * s.1 * g) := fun s => hA'.uni _ (hdq s)
  let Nr : GL RankFourIndex F → ℝ := fun δ => ∏ w : InfinitePlace F, ‖fz (z w)
    (w.embedding (δ.val i1 i1) * w.embedding c + w.embedding (δ.val i1 i3) * 1)
    (w.embedding (δ.val i3 i1) * w.embedding c + w.embedding (δ.val i3 i3) * 1)‖
  have hval : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * L0 c)),
      (∀ i, i ≠ i0 → (g⁻¹ * q.out.1 * g).val i i0 = 0) →
      ‖t q‖ = (‖prodEmbeddings g.val.det‖ * Nr (g⁻¹ * q.out.1 * g))⁻¹ ∧ t q ≠ 0 := by
    intro q hcol
    obtain ⟨b, hb0, hb, hbn⟩ := lim_pair hA' (hdq q.out) hcol hc hs
    have e : ∀ m, termA Γ (g.val * L0 c) (actF g.val (standardFrame₂ (ζ m))) q =
        prodEmbeddings g.val.det * planeFramePairing₂ ((g⁻¹ * q.out.1 * g).val * L0 c) (standardFrame₂ (ζ m)) :=
      fun m => pair_conj g q.out.1 c _
    have ht2 : Tendsto (fun m => (termA Γ (g.val * L0 c) (actF g.val (standardFrame₂ (ζ m))) q)⁻¹) atTop
        (𝓝 (prodEmbeddings g.val.det * b)⁻¹) := by
      simp only [e]
      exact (hb.const_mul _).inv₀ (mul_ne_zero hK hb0)
    have h3 := tendsto_nhds_unique (ht q) ht2
    refine ⟨by rw [h3, norm_inv, norm_mul, hbn], by rw [h3]; exact inv_ne_zero (mul_ne_zero hK hb0)⟩
  have hzero : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * L0 c)),
      (¬ ∀ i, i ≠ i0 → (g⁻¹ * q.out.1 * g).val i i0 = 0) → t q = 0 := by
    intro q hn
    obtain ⟨ℓ, hℓ, hℓc⟩ := (bvTerm : TermLim F) _ (semi_act hL (hA.uni _ q.out.2)) 1 one_pos g hg
    have htq : t q = ℓ (some z) :=
      tendsto_nhds_unique (ht q) (by simpa [termA] using hℓ ζ (some z) hs)
    by_contra hne
    have hle : cuspSubspace₂ g true ≤ spanL (q.out.1.val * (g.val * L0 c)) := hℓc (some z) (htq ▸ hne)
    exact hn (cusp_col (huq q.out) hc hle)
  set q₀ : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * L0 c)) := QuotientGroup.mk 1 with hq₀
  have hst0 : q₀.out ∈ subspaceStabilizer Γ (spanL (g.val * L0 c)) := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabilizer Γ (spanL (g.val * L0 c))) (1 : Γ)
    rw [hq₀, hh, one_mul]
    exact h.2
  have hcol0 : ∀ i, i ≠ i0 → (g⁻¹ * q₀.out.1 * g).val i i0 = 0 := by
    obtain ⟨κ, hκ⟩ := stab_mem hst0 ![1, 0]
    refine col_of_img (huq q₀.out) hc (κ := κ) ?_
    rw [← hκ, L0_mv]
    simp
  have hN0 : Nr (g⁻¹ * q₀.out.1 * g) = ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding c) 1‖ := by
    obtain ⟨κ, hκ⟩ := stab_mem hst0 ![0, 1]
    refine nrm_stab (huq q₀.out) hc (κ := κ) ?_ z
    rw [← hκ, L0_mv]
    simp
  have h0 := hval q₀ hcol0
  refine ⟨h0.2, fun q hq => ?_⟩
  by_cases hcq : ∀ i, i ≠ i0 → (g⁻¹ * q.out.1 * g).val i i0 = 0
  · rw [(hval q hcq).1, h0.1, hN0]
    have hlt : ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding c) 1‖ < Nr (g⁻¹ * q.out.1 * g) := by
      rcases hkey _ (hdq q.out) hcq with hb | hlt
      · exfalso
        obtain ⟨hrow, -⟩ := block_F (huq q.out) hcq
        have hmem : q.out ∈ subspaceStabilizer Γ (spanL (g.val * L0 c)) :=
          stab_of_blk fun κ => span_blk hcq hrow c hb κ
        apply hq
        rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.2 (by simpa using hmem)
      · exact hlt
    have hp : 0 < ∏ w : InfinitePlace F, ‖fz (z w) (w.embedding c) 1‖ := by
      rw [← hN0]
      have := h0.2
      have h1 := h0.1
      by_contra hle
      have hnn : 0 ≤ Nr (g⁻¹ * q₀.out.1 * g) := Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hz0 : Nr (g⁻¹ * q₀.out.1 * g) = 0 := le_antisymm (not_lt.1 hle) hnn
      rw [hz0, mul_zero, _root_.inv_zero] at h1
      exact this (norm_eq_zero.1 h1)
    exact inv_strictAnti₀ (mul_pos hK0 hp) (mul_lt_mul_of_pos_left hlt hK0)
  · rw [hzero q hcq, norm_zero]
    exact norm_pos_iff.2 h0.2

end UniformisedCompactification.EisensteinNonvanishing
end
end
