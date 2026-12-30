import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PairFactorComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ConductorSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.UniformBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem line_facts (σ t : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    ‖(σ : ℂ) + t * I‖ ≤ 1 + |t| ∧ |t| ≤ ‖(σ : ℂ) + t * I‖ ∧ σ ≤ ‖(σ : ℂ) + t * I‖ ∧
      1 + ‖(σ : ℂ) + t * I‖ ≤ 2 * (1 + |t|) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  have a1 : ‖(σ : ℂ) + t * I‖ ≤ σ + |t| := by
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0]
  have a2 : |t| ≤ ‖(σ : ℂ) + t * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + t * I); rw [him] at this; exact this
  have a3 : σ ≤ ‖(σ : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((σ : ℂ) + t * I); rw [hre, abs_of_nonneg h0] at this; exact this
  refine ⟨by linarith, a2, a3, by linarith [abs_nonneg t]⟩

theorem rpow_le_of_one_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

set_option maxHeartbeats 800000 in
theorem exists_weight_bound_on_line (R r : ℕ) (hrR : r + 1 ≤ R) (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ th R / 10)
    (L κ KW : ℝ) (hL0 : 0 ≤ L) (hLN : L ≤ Tw.N) (hκ : 0 < κ)
    (hW : ∀ (i : Fam Tw) (ρ : Form k) (s : ℂ), (base T).rank ρ ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 →
      ‖eps Tw i ρ s * gam Tw ρ s‖ ≤ KW * max (Tw.T i.1 ^ (base T).rank ρ) (((base T).cond ρ * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * s.re)))
    (CA : ℝ) (hA : AsaiGrowthBound (W0 T Tw n gc) (r + 1) CA)
    (C4 Kb : ℝ) (hC4 : 0 ≤ C4) (hKb : 0 < Kb)
    (hbr : ∀ ρ : Form k, (base T).rank ρ ≤ R → Kb * ((base T).cond ρ * (base T).cond ρ) ^ (-C4) ≤ ‖(W0 T Tw n gc).DD ρ ρ 0‖)
    (hc1 : ∀ ρ : Form k, 1 ≤ (base T).cond ρ) (hcS : ∀ ρ : Form k, (base T).cond (conjugateDualForm ρ) = (base T).cond ρ)
    (hrS : ∀ ρ : Form k, (base T).rank (conjugateDualForm ρ) = (base T).rank ρ) (hT1 : ∀ i : Fam Tw, 1 ≤ Tw.T i.1) :
    ∃ B, 0 ≤ B ∧ ∀ (i : Fam Tw) (ρ : Form k) (t : ℝ), (base T).rank ρ ≤ r + 1 →
      ‖om T Tw n gc i ρ (σ + t * I)‖ ≤ B * ((Tw.T i.1 : ℝ) ^ (base T).rank ρ) ^ (-(Tw.N * σ - σ * L)) *
        ((base T).cond ρ * (1 + |t|)) ^ (|CA| + 4 + 2 * C4 - κ * σ * L) := by
  obtain ⟨KA, hKA⟩ := hA 1 one_pos
  set KW' := max KW 0
  set KA' := max KA 0
  refine ⟨KW' * (KA' * KA') * (4 : ℝ) ^ (|CA| + 4) / (σ * σ) / Kb, by positivity, fun i ρ t hρ => ?_⟩
  have hθ : th R ≤ 1 := by unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  have hσ1 : σ ≤ 1 / 2 := by linarith
  have hσ2 : 2 * σ ≤ 1 / (((r + 1 : ℕ) : ℝ) ^ 2 + 1) := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hrR
    have h2 : 1 / ((R : ℝ) ^ 2 + 1) ≤ 1 / (((r + 1 : ℕ) : ℝ) ^ 2 + 1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) (r + 1)])
    have : th R = 1 / ((R : ℝ) ^ 2 + 1) := rfl
    linarith [th_pos R]
  set s : ℂ := (σ : ℂ) + t * I
  obtain ⟨ls1, ls2, ls3, ls4⟩ := line_facts σ t hσ0.le (by linarith)
  have hre : s.re = σ := by simp [s]
  have hy1 : 1 ≤ (base T).cond ρ * (1 + |t|) := by nlinarith [hc1 ρ, abs_nonneg t]
  set y := (base T).cond ρ * (1 + |t|) with hy
  have hRρ : (base T).rank ρ ≤ R := le_trans hρ hrR
  have hN : (0 : ℝ) < Tw.N := by have := Tw.odd; have : 0 < Tw.N := Odd.pos this; exact_mod_cast this
  have ha : ‖eps Tw i ρ s * gam Tw ρ s‖ ≤ KW' * ((Tw.T i.1 : ℝ) ^ (base T).rank ρ) ^ (-(Tw.N * σ - σ * L)) * y ^ (-(κ * σ * L)) := by
    have h1 := hW i ρ s hRρ (by rw [hre]; linarith) (by rw [hre]; exact hσ)
    rw [hre] at h1
    have ha1 : (1 : ℝ) ≤ (Tw.T i.1 : ℝ) ^ (base T).rank ρ := one_le_pow₀ (hT1 i)
    have hb1 : 1 ≤ ((base T).cond ρ * (1 + ‖s‖)) ^ κ := Real.one_le_rpow (by nlinarith [hc1 ρ, norm_nonneg s]) hκ.le
    have hm := max_rpow_le _ _ (Tw.N * σ) (L / Tw.N) ha1 hb1 (by positivity) (by positivity) ((div_le_one hN).2 hLN)
    have e1 : Tw.N * σ * (1 - L / Tw.N) = Tw.N * σ - σ * L := by field_simp
    have e2 : Tw.N * σ * (L / Tw.N) = σ * L := by field_simp
    rw [e1, e2] at hm
    have hb2 : (((base T).cond ρ * (1 + ‖s‖)) ^ κ) ^ (-(σ * L)) ≤ y ^ (-(κ * σ * L)) := by
      rw [← Real.rpow_mul (by nlinarith [hc1 ρ, norm_nonneg s])]
      rw [show κ * -(σ * L) = -(κ * σ * L) by ring]
      refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by have := mul_nonneg (mul_nonneg hκ.le hσ0.le) hL0; linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hc1 ρ])
    calc ‖eps Tw i ρ s * gam Tw ρ s‖ ≤ KW * max ((Tw.T i.1 : ℝ) ^ (base T).rank ρ) (((base T).cond ρ * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * σ)) := h1
      _ ≤ KW' * max ((Tw.T i.1 : ℝ) ^ (base T).rank ρ) (((base T).cond ρ * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * σ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ KW' * (((Tw.T i.1 : ℝ) ^ (base T).rank ρ) ^ (-(Tw.N * σ - σ * L)) * (((base T).cond ρ * (1 + ‖s‖)) ^ κ) ^ (-(σ * L))) :=
          mul_le_mul_of_nonneg_left hm (le_max_right _ _)
      _ ≤ KW' * (((Tw.T i.1 : ℝ) ^ (base T).rank ρ) ^ (-(Tw.N * σ - σ * L)) * y ^ (-(κ * σ * L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 (by positivity)) (le_max_right _ _)
      _ = _ := by ring
  have h4y : ∀ z : ℂ, ‖z‖ = 2 * ‖s‖ → 1 + ‖z‖ ≤ 4 * (1 + |t|) := fun z hz => by rw [hz]; linarith
  have hb : ‖AsC (W0 T Tw n gc) 1 (conjugateDualForm ρ) (-s)‖ ≤ KA' * (4 * y) ^ (|CA| + 2) := by
    have h1 := hKA 1 (conjugateDualForm ρ) (by rw [hrS]; exact hρ) (-2 * s)
      (by rw [show (-2 * s).re = -(2 * σ) by simp [hre], neg_div]; linarith) (by simp [hre]; linarith)
    rw [show -2 * s / 2 = -s by ring, hcS] at h1
    have hz : ‖-2 * s‖ = 2 * ‖s‖ := by rw [norm_mul, norm_neg]; simp
    have q1 : ‖-2 * s + 1‖ ≤ 4 * y := by
      refine le_trans (norm_add_le _ _) ?_
      rw [hz, norm_one]; nlinarith [hc1 ρ, abs_nonneg t]
    have q2 : 1 ≤ (base T).cond ρ * (1 + ‖-2 * s‖) := by nlinarith [hc1 ρ, norm_nonneg (-2 * s)]
    have q3 : (base T).cond ρ * (1 + ‖-2 * s‖) ≤ 4 * y := by
      have := h4y (-2 * s) hz; rw [hy]; nlinarith [hc1 ρ]
    have q4 : CA * max (-(-2 * s).re) 0 + 1 ≤ |CA| + 1 := by
      have : max (-(-2 * s).re) 0 = 2 * σ := by simp [hre]; linarith
      rw [this]; nlinarith [le_abs_self CA, abs_nonneg CA]
    have q5 : ((base T).cond ρ * (1 + ‖-2 * s‖)) ^ (CA * max (-(-2 * s).re) 0 + 1) ≤ (4 * y) ^ (|CA| + 1) :=
      le_trans (rpow_le_of_one_le q2 q4) (Real.rpow_le_rpow (by linarith) q3 (by positivity))
    have h4 : 0 < 4 * y := by linarith
    calc ‖AsC (W0 T Tw n gc) 1 (conjugateDualForm ρ) (-s)‖ ≤ KA * ‖-2 * s + 1‖ * ((base T).cond ρ * (1 + ‖-2 * s‖)) ^ (CA * max (-(-2 * s).re) 0 + 1) := h1
      _ ≤ KA' * (4 * y) * (4 * y) ^ (|CA| + 1) := by
          refine mul_le_mul (mul_le_mul (le_max_left _ _) q1 (norm_nonneg _) (le_max_right _ _)) q5 (by positivity) (by positivity)
      _ = _ := by
          have e : (4 * y) ^ (|CA| + 2) = (4 * y) * (4 * y) ^ (|CA| + 1) := by
            rw [show |CA| + 2 = (|CA| + 1) + 1 by ring, Real.rpow_add h4 (|CA| + 1) 1, Real.rpow_one]; ring
          rw [e]; ring
  have hc : ‖AsC (W0 T Tw n gc) (-1) ρ s‖ ≤ KA' * (4 * y) ^ (2 : ℝ) := by
    have h1 := hKA (-1) ρ hρ (2 * s)
      (by rw [show (2 * s).re = 2 * σ by simp [hre], neg_div]; have : (0:ℝ) ≤ 1 / (((r + 1 : ℕ) : ℝ) ^ 2 + 1) := by positivity
          linarith) (by simp [hre]; linarith)
    rw [show 2 * s / 2 = s by ring] at h1
    have hz : ‖2 * s‖ = 2 * ‖s‖ := by rw [norm_mul]; simp
    have q1 : ‖2 * s + 1‖ ≤ 4 * y := by
      refine le_trans (norm_add_le _ _) ?_
      rw [hz, norm_one]; nlinarith [hc1 ρ, abs_nonneg t]
    have q3 : (base T).cond ρ * (1 + ‖2 * s‖) ≤ 4 * y := by
      have := h4y (2 * s) hz; rw [hy]; nlinarith [hc1 ρ]
    have e0 : CA * max (-(2 * s).re) 0 + 1 = 1 := by
      have : max (-(2 * s).re) 0 = 0 := by simp [hre]; linarith
      rw [this]; ring
    rw [e0, Real.rpow_one] at h1
    calc ‖AsC (W0 T Tw n gc) (-1) ρ s‖ ≤ KA * ‖2 * s + 1‖ * ((base T).cond ρ * (1 + ‖2 * s‖)) := h1
      _ ≤ KA' * (4 * y) * (4 * y) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) q1 (norm_nonneg _) (le_max_right _ _)) q3
            (by nlinarith [hc1 ρ, norm_nonneg (2 * s)]) (by positivity)
      _ = _ := by rw [Real.rpow_two]; ring
  have he : ((W0 T Tw n gc).Res ρ)⁻¹ ≤ Kb⁻¹ * y ^ (2 * C4) := by
    have h1 := hbr ρ hRρ
    have hcc : 0 < (base T).cond ρ * (base T).cond ρ := by nlinarith [hc1 ρ]
    have hlb : 0 < Kb * ((base T).cond ρ * (base T).cond ρ) ^ (-C4) := mul_pos hKb (Real.rpow_pos_of_pos hcc _)
    have h2 : ((W0 T Tw n gc).Res ρ)⁻¹ ≤ (Kb * ((base T).cond ρ * (base T).cond ρ) ^ (-C4))⁻¹ := inv_anti₀ hlb h1
    have h3 : (Kb * ((base T).cond ρ * (base T).cond ρ) ^ (-C4))⁻¹ = Kb⁻¹ * ((base T).cond ρ * (base T).cond ρ) ^ C4 := by
      rw [mul_inv, Real.rpow_neg hcc.le, inv_inv]
    have hcy : (base T).cond ρ ≤ y := by rw [hy]; nlinarith [hc1 ρ, abs_nonneg t]
    have h4 : ((base T).cond ρ * (base T).cond ρ) ^ C4 ≤ (y * y) ^ C4 :=
      Real.rpow_le_rpow hcc.le (mul_le_mul hcy hcy (by linarith [hc1 ρ]) (by linarith)) hC4
    have h5 : (y * y) ^ C4 = y ^ (2 * C4) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h3] at h2
    calc ((W0 T Tw n gc).Res ρ)⁻¹ ≤ Kb⁻¹ * ((base T).cond ρ * (base T).cond ρ) ^ C4 := h2
      _ ≤ Kb⁻¹ * (y * y) ^ C4 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hKb.le)
      _ = _ := by rw [h5]
  have hs0 : 0 < ‖s‖ := by linarith
  have hR0 : 0 ≤ (W0 T Tw n gc).Res ρ := by unfold TowerWithFamilies.Res; positivity
  have hom : ‖om T Tw n gc i ρ s‖ = ‖eps Tw i ρ s * gam Tw ρ s‖ * (‖AsC (W0 T Tw n gc) 1 (conjugateDualForm ρ) (-s)‖ / ‖s‖) *
      (‖AsC (W0 T Tw n gc) (-1) ρ s‖ / ‖s‖) * ((W0 T Tw n gc).Res ρ)⁻¹ := by
    unfold om
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hR0]
    ring
  have hy0 : 0 < y := by linarith
  have h4y0 : 0 < 4 * y := by linarith
  set a := ((Tw.T i.1 : ℝ) ^ (base T).rank ρ) ^ (-(Tw.N * σ - σ * L))
  have ha0 : 0 ≤ a := Real.rpow_nonneg (pow_nonneg (by linarith [hT1 i]) _) _
  have hq1 : ‖AsC (W0 T Tw n gc) 1 (conjugateDualForm ρ) (-s)‖ / ‖s‖ ≤ KA' * (4 * y) ^ (|CA| + 2) / σ :=
    div_le_div₀ (by positivity) hb hσ0 ls3
  have hq2 : ‖AsC (W0 T Tw n gc) (-1) ρ s‖ / ‖s‖ ≤ KA' * (4 * y) ^ (2 : ℝ) / σ :=
    div_le_div₀ (by positivity) hc hσ0 ls3
  rw [hom]
  calc ‖eps Tw i ρ s * gam Tw ρ s‖ * (‖AsC (W0 T Tw n gc) 1 (conjugateDualForm ρ) (-s)‖ / ‖s‖) *
        (‖AsC (W0 T Tw n gc) (-1) ρ s‖ / ‖s‖) * ((W0 T Tw n gc).Res ρ)⁻¹
      ≤ (KW' * a * y ^ (-(κ * σ * L))) * (KA' * (4 * y) ^ (|CA| + 2) / σ) * (KA' * (4 * y) ^ (2 : ℝ) / σ) *
          (Kb⁻¹ * y ^ (2 * C4)) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul ha hq1 (by positivity) (by positivity)) hq2 (by positivity)
          (by positivity)) he (by positivity) (by positivity)
    _ = KW' * (KA' * KA') / (σ * σ) / Kb * a * ((4 * y) ^ (|CA| + 2) * (4 * y) ^ (2 : ℝ)) *
          (y ^ (-(κ * σ * L)) * y ^ (2 * C4)) := by ring
    _ = KW' * (KA' * KA') * (4 : ℝ) ^ (|CA| + 4) / (σ * σ) / Kb * a * y ^ (|CA| + 4 + 2 * C4 - κ * σ * L) := by
        have e1 : (4 * y) ^ (|CA| + 2) * (4 * y) ^ (2 : ℝ) = (4 * y) ^ (|CA| + 4) := by
          rw [← Real.rpow_add h4y0]; ring_nf
        have e2 : (4 * y) ^ (|CA| + 4) = (4 : ℝ) ^ (|CA| + 4) * y ^ (|CA| + 4) := Real.mul_rpow (by norm_num) hy0.le
        have e3 : y ^ (|CA| + 4) * (y ^ (-(κ * σ * L)) * y ^ (2 * C4)) = y ^ (|CA| + 4 + 2 * C4 - κ * σ * L) := by
          rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; ring_nf
        rw [e1, e2, ← e3]; ring

end ArtinGaloisProofs.a12_s4
