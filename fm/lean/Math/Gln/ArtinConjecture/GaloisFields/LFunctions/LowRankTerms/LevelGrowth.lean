import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomial
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.DirichletPolynomialTerms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.LowRankBound

theorem core {ι : Type} {Xc : ι → Type} [∀ c, MeasurableSpace (Xc c)] (ν : ∀ c, Measure (Xc c)) (a : ι → ℂ)
    (d m : ∀ c, Xc c → ℂ) (w : ∀ c, Xc c → ℝ) (E : ℂ) (B Q : ℝ) (hB : 0 ≤ B) (ha : ∀ c, ‖a c‖ ≤ 1)
    (hs : HasSum (fun c => a c * ∫ t, d c t * m c t ∂ν c) E)
    (hm : ∀ c t, ‖m c t‖ ≤ B * w c t)
    (hQ : ∑' c, ∫⁻ t, ENNReal.ofReal (w c t * ‖d c t‖) ∂ν c ≤ ENNReal.ofReal Q) :
    ‖E‖ ≤ B * max Q 0 := by
  have h1 : ‖E‖ₑ ≤ ∑' c, ‖a c * ∫ t, d c t * m c t ∂ν c‖ₑ := hs.tsum_eq ▸ enorm_tsum_le_tsum_enorm
  have h2 : ∀ c, ‖a c * ∫ t, d c t * m c t ∂ν c‖ₑ ≤
      ENNReal.ofReal B * ∫⁻ t, ENNReal.ofReal (w c t * ‖d c t‖) ∂ν c := by
    intro c
    rw [enorm_mul]
    have ha' : ‖a c‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (ha c)
    calc ‖a c‖ₑ * ‖∫ t, d c t * m c t ∂ν c‖ₑ ≤ 1 * ∫⁻ t, ‖d c t * m c t‖ₑ ∂ν c :=
          mul_le_mul' ha' (enorm_integral_le_lintegral_enorm _)
      _ = ∫⁻ t, ‖d c t * m c t‖ₑ ∂ν c := one_mul _
      _ ≤ ∫⁻ t, ENNReal.ofReal B * ENNReal.ofReal (w c t * ‖d c t‖) ∂ν c := by
          refine lintegral_mono fun t => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hB, norm_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hm c t
          calc ‖d c t‖ * ‖m c t‖ ≤ ‖d c t‖ * (B * w c t) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ = B * (w c t * ‖d c t‖) := by ring
      _ = ENNReal.ofReal B * ∫⁻ t, ENNReal.ofReal (w c t * ‖d c t‖) ∂ν c :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h3 : ‖E‖ₑ ≤ ENNReal.ofReal (B * max Q 0) := by
    calc ‖E‖ₑ ≤ ∑' c, ENNReal.ofReal B * ∫⁻ t, ENNReal.ofReal (w c t * ‖d c t‖) ∂ν c :=
          h1.trans (ENNReal.tsum_le_tsum h2)
      _ = ENNReal.ofReal B * ∑' c, ∫⁻ t, ENNReal.ofReal (w c t * ‖d c t‖) ∂ν c := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal Q := by gcongr
      _ = ENNReal.ofReal (B * max Q 0) := by
          rw [ENNReal.ofReal_mul hB]; congr 1
          rcases le_total Q 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
          · rw [max_eq_left h]
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (le_max_right _ _))).1 h3

theorem T_tendsto {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower k) :
    Tendsto (fun e : ℕ => Tw.T e) atTop atTop := by
  have hP : (2 : ℝ) ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w := by
    obtain ⟨w₀, hw₀⟩ := Tw.ne
    rw [← Finset.mul_prod_erase _ _ hw₀]
    have h1 : (1 : ℝ) ≤ ∏ w ∈ Tw.Sd.erase w₀, RamanujanSelberg.q w := by
      calc (1 : ℝ) = ∏ w ∈ Tw.Sd.erase w₀, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => by
          linarith [ArtinGaloisProofs.e_moments.two_le_q w]
    nlinarith [ArtinGaloisProofs.e_moments.two_le_q w₀]
  have hT : ∀ e, Tw.T e = (∏ w ∈ Tw.Sd, RamanujanSelberg.q w) ^ e := fun e => by
    simp only [ArtinGalois.FieldTowers.Tower.T, Finset.prod_pow]
  simp only [hT]
  exact tendsto_pow_atTop_atTop_of_one_lt (by linarith)

end ArtinGaloisProofs.LowRankBound
