import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.FrobeniusBinomial
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.RelativeError
namespace PadicSections.G.CyclotomicUniformizerNorm
open PadicSections.G.SectionDatumSenTheory

theorem norm_l (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h0 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by
    first | rfl | simp
  rw [e, Padic.norm_p] at h0
  exact h0

theorem pi_data (hG1 : G1) (l : ℕ) [Fact l.Prime] (N : ℕ) : ∃ ζ' : ℂ_[l], ζ' ∈ PadicCyclotomicLayer l (N + 3) ∧
    ζ' ^ l - 1 ∈ PadicCyclotomicLayer l (N + 2) ∧ 0 < ‖ζ' ^ l - 1‖ ∧ ‖ζ' ^ l - 1‖ < 1 ∧
    ‖(ζ' ^ l - 1) - (ζ' - 1) ^ l‖ ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) * ‖ζ' ^ l - 1‖ ∧
    ‖ζ' ^ l - 1‖ ^ Module.finrank ℚ_[l] (PadicCyclotomicLayer l (N + 2)) = (l : ℝ)⁻¹ := by
  have hp : l.Prime := Fact.out
  have : NeZero ((l ^ (N + 3) : ℕ) : ℂ_[l]) := ⟨by exact_mod_cast (pow_pos hp.pos _).ne'⟩
  obtain ⟨ζ', hz'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] (l ^ (N + 3))
  have hz : IsPrimitiveRoot (ζ' ^ l) (l ^ (N + 2)) :=
    hz'.pow (pow_pos hp.pos _) (by ring)
  have hG := (hG1 l).1 (N + 1) (ζ' ^ l) hz
  obtain ⟨hn1, -, hfr⟩ := hG
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0 : ℝ) < l := by linarith
  set φ : ℕ := l ^ (N + 1) * (l - 1) with hφ
  have hφR : ((l : ℝ) ^ (N + 1) * ((l : ℝ) - 1)) = (φ : ℝ) := by
    rw [hφ, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hφ2 : (2 : ℝ) ≤ φ := by
    have h1 : 2 ≤ l ^ (N + 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) l)
    have h2 : 1 ≤ l - 1 := by have := hp.two_le; omega
    have : 2 ≤ φ := by rw [hφ]; nlinarith
    exact_mod_cast this
  rw [hφR] at hn1
  have hφ0 : (0 : ℝ) < φ := by linarith
  refine ⟨ζ', IntermediateField.subset_adjoin _ _ hz'.pow_eq_one,
    sub_mem (IntermediateField.subset_adjoin _ _ hz.pow_eq_one) (one_mem _), ?_, ?_, ?_, ?_⟩
  · rw [hn1]; exact Real.rpow_pos_of_pos hl0 _
  · rw [hn1]; apply Real.rpow_lt_one_of_one_lt_of_neg hl1
    have : 0 < 1 / (φ : ℝ) := by positivity
    linarith
  · have hge : (l : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ζ' ^ l - 1‖ := by
      rw [hn1]
      apply Real.rpow_le_rpow_of_exponent_le hl1.le
      rw [neg_le_neg_iff]
      rw [div_le_div_iff₀ hφ0 (by norm_num)]
      linarith
    have hzn : ‖ζ'‖ = 1 := by
      have h2 := congrArg norm hz'.pow_eq_one
      rw [norm_pow, norm_one] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.pos _).ne').mp h2
    have hb := PadicSections.G.PadicBinomialBound.binom_bd ζ' (-1) 1 (by rw [hzn, one_pow]) (by rw [norm_neg, norm_one, one_pow])
    have hc : ‖(-1 : ℂ_[l]) ^ l + 1‖ ≤ (l : ℝ)⁻¹ := by
      rcases hp.eq_two_or_odd' with h2 | hodd
      · subst h2
        have := norm_l 2
        rw [show ((-1 : ℂ_[2]) ^ 2 + 1) = (2 : ℂ_[2]) by norm_num]
        simpa using this.le
      · rw [hodd.neg_one_pow]; simp [hl0.le]
    have e : (ζ' ^ l - 1) - (ζ' - 1) ^ l = -((ζ' + -1) ^ l - ζ' ^ l - (-1) ^ l) - ((-1) ^ l + 1) := by ring
    rw [e]
    refine (PadicSections.G.RelativeError.norm_sub_le_max_norm₉ _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]
      calc _ ≤ (l : ℝ)⁻¹ * 1 := hb
        _ = (l : ℝ) ^ (-(1 / 2 : ℝ)) * (l : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hl0, mul_one, show (-(1 / 2 : ℝ)) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hl0.le _)
    · calc _ ≤ (l : ℝ)⁻¹ := hc
        _ = (l : ℝ) ^ (-(1 / 2 : ℝ)) * (l : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hl0, show (-(1 / 2 : ℝ)) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hl0.le _)
  · rw [hfr, hn1, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    rw [show -(1 / (φ : ℝ)) * ((l ^ (N + 1) * (l - 1) : ℕ) : ℝ) = -1 by
      rw [← hφ]; field_simp]
    exact Real.rpow_neg_one _

end PadicSections.G.CyclotomicUniformizerNorm
