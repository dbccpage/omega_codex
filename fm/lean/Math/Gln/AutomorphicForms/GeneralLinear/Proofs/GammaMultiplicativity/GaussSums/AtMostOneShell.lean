import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedFirstRow
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open Filter Complex MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussSumSingleShell₂

variable {K : Type} [NormedField K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]

def X (ξ : Kˣ →* ℂˣ) (x : K) : ℂ := if h : x = 0 then 0 else (ξ (Units.mk0 x h) : ℂ)

theorem X_unit (ξ : Kˣ →* ℂˣ) (u : Kˣ) : X ξ u.val = ξ u := by simp [X, u.ne_zero]

theorem X_mul (ξ : Kˣ →* ℂˣ) (a : Kˣ) (x : K) : X ξ (a.val * x) = ξ a * X ξ x := by
  by_cases hx : x = 0
  · simp [hx, X]
  · lift x to Kˣ using isUnit_iff_ne_zero.2 hx
    rw [← Units.val_mul, X_unit, X_unit, map_mul, Units.val_mul]

structure Dat (μ : Measure K) (ψ : K → ℂ) (ρ : ℝ) (ξ : Kˣ →* ℂˣ) (ϖ : Kˣ) (t : K) : Prop where
  sc : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ
  pos : 0 < ρ
  add : ∀ x y, ψ (x + y) = ψ x * ψ y
  one : ∀ x, ‖x‖ ≤ ρ → ψ x = 1
  non : ∀ x, ρ < ‖x‖ → ∃ y, ‖y‖ ≤ 1 ∧ ψ (x * y) ≠ 1
  t0 : t ≠ 0
  t1 : ‖t‖ < 1
  xt : ∀ x : Kˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1
  p1 : ‖ϖ.val‖ < 1
  xp : ξ ϖ = 1
  val : ∀ x : K, x ≠ 0 → ∃ e : ℤ, ‖x‖ = ‖ϖ.val‖ ^ e
  ne : ξ ≠ 1

def gI (ψ : K → ℂ) (ξ : Kˣ →* ℂˣ) (ϖ : Kˣ) (e : ℤ) (x : K) : ℂ := if ‖x‖ = ‖ϖ.val‖ ^ e then ψ x * X ξ x else 0

variable {μ : Measure K} {ψ : K → ℂ} {ρ : ℝ} {ξ : Kˣ →* ℂˣ} {ϖ : Kˣ} {t : K}

theorem int_mul (sc : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) (a : K) (ha : a ≠ 0) (g : K → ℂ) :
    ∫ x, g (a * x) ∂μ = ‖a‖⁻¹ • ∫ x, g x ∂μ := by
  have h := integral_map_equiv (μ := μ) (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv g
  have h2 : μ.map (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv = ENNReal.ofReal ‖a‖⁻¹ • μ := sc a ha
  rw [h2, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  exact h.symm

theorem l2 (D : Dat μ ψ ρ ξ ϖ t) {e : ℤ} (hI : ∫ x, gI ψ ξ ϖ e x ∂μ ≠ 0) (u : Kˣ) (hu : ‖u.val‖ = 1)
    (hψ : ∀ x, ‖x‖ = ‖ϖ.val‖ ^ e → ψ (x * (u.val - 1)) = 1) : ξ u = 1 := by
  have h := int_mul D.sc u.val u.ne_zero (gI ψ ξ ϖ e)
  have h2 : (fun x => gI ψ ξ ϖ e (u.val * x)) = fun x => (ξ u : ℂ) * gI ψ ξ ϖ e x := by
    funext x; unfold gI; rw [norm_mul, hu, one_mul]
    split_ifs with hx
    · rw [X_mul, show u.val * x = x + x * (u.val - 1) by ring, D.add, hψ x hx]; ring
    · simp
  rw [h2, integral_const_mul, hu, inv_one, one_smul] at h
  have h3 : ((ξ u : ℂ) - 1) * ∫ x, gI ψ ξ ϖ e x ∂μ = 0 := by linear_combination h
  have h4 := (mul_eq_zero.1 h3).resolve_right hI
  exact Units.ext (by simpa using sub_eq_zero.1 h4)

theorem l3 [μ.IsAddHaarMeasure] (D : Dat μ ψ ρ ξ ϖ t) {e : ℤ} (hI : ∫ x, gI ψ ξ ϖ e x ∂μ ≠ 0) (z : K)
    (h1 : ∀ x, ‖x + z‖ = ‖ϖ.val‖ ^ e ↔ ‖x‖ = ‖ϖ.val‖ ^ e) (h2 : ∀ x, ‖x‖ = ‖ϖ.val‖ ^ e → X ξ (x + z) = X ξ x) : ψ z = 1 := by
  have h := integral_add_right_eq_self (μ := μ) (gI ψ ξ ϖ e) z
  have h3 : (fun x => gI ψ ξ ϖ e (x + z)) = fun x => ψ z * gI ψ ξ ϖ e x := by
    funext x; unfold gI
    by_cases hx : ‖x‖ = ‖ϖ.val‖ ^ e
    · rw [if_pos hx, if_pos ((h1 x).2 hx), h2 x hx, D.add]; ring
    · rw [if_neg hx, if_neg (fun h => hx ((h1 x).1 h))]; simp
  rw [h3, integral_const_mul] at h
  have h4 : (ψ z - 1) * ∫ x, gI ψ ξ ϖ e x ∂μ = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hI)

theorem ppos (ϖ : Kˣ) : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero

theorem exists_unit_character_ne_one (D : Dat μ ψ ρ ξ ϖ t) : ∃ u : Kˣ, ‖u.val‖ = 1 ∧ ξ u ≠ 1 := by
  by_contra hc
  push Not at hc
  refine D.ne (MonoidHom.ext fun x => ?_)
  obtain ⟨m, hm⟩ := D.val x.val x.ne_zero
  have h1 := hc (x * ϖ ^ (-m)) (by
    rw [Units.val_mul, norm_mul, hm, Units.val_zpow_eq_zpow_val, norm_zpow, ← zpow_add₀ (ppos ϖ).ne']; simp)
  rw [map_mul, map_zpow, D.xp] at h1
  simpa using h1

theorem norm_add_eq_of_norm_lt {x z : K} (h : ‖z‖ < ‖x‖) : ‖x + z‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne']; exact max_eq_left h.le

theorem l4 [μ.IsAddHaarMeasure] (D : Dat μ ψ ρ ξ ϖ t) {e e' : ℤ} (hee : e < e') (hI : ∫ x, gI ψ ξ ϖ e x ∂μ ≠ 0) (hI' : ∫ x, gI ψ ξ ϖ e' x ∂μ ≠ 0) : False := by
  have hp := ppos ϖ
  set π := ‖ϖ.val‖ with hπ
  set r := ρ * π ^ (-e') with hr
  have sa : ∀ u : Kˣ, ‖u.val‖ = 1 → ‖u.val - 1‖ ≤ r → ξ u = 1 := by
    intro u hu hur
    refine l2 D hI' u hu fun x hx => D.one _ ?_
    rw [norm_mul, hx]
    calc π ^ e' * ‖u.val - 1‖ ≤ π ^ e' * r := mul_le_mul_of_nonneg_left hur (by positivity)
      _ = ρ := by rw [hr, zpow_neg]; field_simp
  have sb : r < 1 := by
    by_contra hc
    obtain ⟨u, hu, hu1⟩ := exists_unit_character_ne_one D
    refine hu1 (sa u hu (le_trans ?_ (not_lt.1 hc)))
    have := IsUltrametricDist.norm_add_le_max u.val (-1)
    rw [hu, norm_neg, norm_one, max_self, ← sub_eq_add_neg] at this; exact this
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow D.pos ((one_lt_inv₀ hp).2 D.p1)
  obtain ⟨y, hy, hy1⟩ := D.non ((ϖ⁻¹ ^ (m + 1) : Kˣ) : K) (by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_inv_eq_inv_val, norm_inv]; exact hm2)
  refine hy1 (l3 D hI _ ?_ ?_)
  all_goals
    have hz : ‖((ϖ⁻¹ ^ (m + 1) : Kˣ) : K) * y‖ ≤ r * π ^ e := by
      rw [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_inv_eq_inv_val, norm_inv]
      calc π⁻¹ ^ (m + 1) * ‖y‖ ≤ π⁻¹ ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left hy (by positivity)
        _ = π⁻¹ ^ m * π⁻¹ := by rw [mul_one, zpow_add₀ (inv_ne_zero hp.ne'), zpow_one]
        _ ≤ ρ * π⁻¹ := mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = ρ * π ^ (-1 : ℤ) := by rw [zpow_neg, zpow_one]
        _ ≤ ρ * π ^ (e - e') := mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hp D.p1.le (by omega)) D.pos.le
        _ = r * π ^ e := by rw [hr, mul_assoc, ← zpow_add₀ hp.ne']; congr 2; ring
    have hz2 : ‖((ϖ⁻¹ ^ (m + 1) : Kˣ) : K) * y‖ < π ^ e := lt_of_le_of_lt hz (by
      have : 0 < π ^ e := by positivity
      nlinarith)
    generalize ((ϖ⁻¹ ^ (m + 1) : Kˣ) : K) * y = z at hz hz2
  · intro x
    constructor
    · intro h
      have := norm_add_eq_of_norm_lt (x := x + z) (z := -z) (by rw [norm_neg, h]; exact hz2)
      rw [add_neg_cancel_right] at this; rw [this, h]
    · intro h; rw [norm_add_eq_of_norm_lt (by rw [h]; exact hz2), h]
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; exact (zpow_pos hp e).ne hx
    have hzx : ‖z / x‖ ≤ r := by rw [norm_div, hx, div_le_iff₀ (zpow_pos hp e)]; exact hz
    have hn : ‖1 + z / x‖ = 1 := by rw [norm_add_eq_of_norm_lt (by rw [norm_one]; exact lt_of_le_of_lt hzx sb), norm_one]
    have hu0 : 1 + z / x ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
    have := X_mul ξ (Units.mk0 _ hu0) x
    rw [sa (Units.mk0 _ hu0) hn (by simpa using hzx)] at this
    simp only [Units.val_mk0, Units.val_one, one_mul] at this
    rw [← this]; congr 1; field_simp

end GeneralLinearForms.Proofs₂.GaussSumSingleShell₂
