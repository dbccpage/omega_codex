import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem hyodoKummerIndependenceUniform_thm : HyodoKummerIndependenceUniform.{0} := by
  intro p _ N r0
  exact ⟨(N : ℝ) + 2 - Real.logb p r0, fun CC _ _ _ _ _ S hN hr =>
    HyB_unif_of_inputs_thm p N r0 CC S hN hr (AbsoluteGrothendieck.GaussFields.KummerTowerAverages.R6_thm S)
      (fun ε r κ hK => axLemmaTowerLimit_of_isKummerData S ε r κ hK)⟩

theorem cupSymmetryBound_thm : cupSymmetryBound.{0} := by
  intro p _ CC _ _ _ _ _ S
  exact cupSymmetryBoundOfInputs_thm p CC S (AbsoluteGrothendieck.GaussFields.KummerTowerAverages.R6_thm S)
    (fun ε r κ hK => ⟨axLemmaTowerLimit_of_isKummerData S ε r κ hK,
      almostTraceOfTraceLemma_thm AbsoluteGrothendieck.GaussFields.AlmostPurity₂.almostPurity_holds p CC S ε r κ hK⟩)

theorem kummerLogDerivCoboundary_thm : kummerLogDerivCoboundary.{0} := by
  intro p _ CC _ _ _ _ _ S
  exact kummerLogDerivOfAxLemma_thm p CC S (axLemmaBaseField_holds S)

theorem hyodoKummerCupIndependenceUniform_thm : HyodoKummerCupIndependenceUniform.{0} := by
  intro p _ N r0
  refine ⟨3 + 2 * (N : ℝ) - Real.logb p r0, fun CC _ _ _ _ _ S hN hr => ?_⟩
  obtain ⟨m0, hm0, H⟩ := cupSymmetryBound_thm p CC S
  intro ε r κ hK k β z hβ hz1 hzf hdz i l hil
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 < r0 := by rw [← hr]; exact norm_pos_iff.2 (de_ne_zero_of_charZero S)
  let γ : Fin S.g → Fin S.g → CC := fun i l => if i < l then β i l else 0
  have hγ : ∀ j l, γ j l ∈ S.FF ∧ ‖γ j l‖ ≤ 1 := by
    intro j l; simp only [γ]; split_ifs
    · exact hβ j l
    · exact ⟨S.FF.zero_mem, by simp⟩
  have hsum : ∀ σ τ : isometricAutFixing S.FF, ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ) =
      ∑ j, ∑ l, (if j < l then β j l * S.zp (κ j σ) * S.zp (κ l τ) else 0) := by
    intro σ τ
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [γ]; split_ifs <;> simp
  have h := H ε r κ hK k γ z hγ hz1 hzf (fun σ τ => by rw [hsum]; exact hdz σ τ) i l
  have hγil : γ i l - γ l i = β i l := by
    simp only [γ, if_pos hil, if_neg (lt_asymm hil), sub_zero]
  rw [hγil, norm_mul, norm_mul, hr, gaussFieldSetting_norm_prime_pow S] at h
  have hpn : (0 : ℝ) < (p : ℝ) ^ (-(((3 + 2 * m0 : ℕ)) : ℝ)) := Real.rpow_pos_of_pos hp0 _
  have hb : ‖β i l‖ ≤ (p : ℝ) ^ (-(k : ℝ)) / (r0 * (p : ℝ) ^ (-(((3 + 2 * m0 : ℕ)) : ℝ))) := by
    rw [le_div_iff₀ (mul_pos hr0 hpn)]; linarith [h]
  have hb2 : (p : ℝ) ^ (-(k : ℝ)) / (r0 * (p : ℝ) ^ (-(((3 + 2 * m0 : ℕ)) : ℝ))) =
      (p : ℝ) ^ (-(k : ℝ)) * (p : ℝ) ^ (((3 + 2 * m0 : ℕ)) : ℝ) / r0 := by
    rw [Real.rpow_neg hp0.le (((3 + 2 * m0 : ℕ)) : ℝ)]
    have : (0 : ℝ) < (p : ℝ) ^ (((3 + 2 * m0 : ℕ)) : ℝ) := Real.rpow_pos_of_pos hp0 _
    field_simp
  rw [hb2] at hb
  refine hb.trans ?_
  have hm0N : m0 ≤ N := by
      have := Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := m0)
      rw [← hN]; omega
  have e1 : (p : ℝ) ^ (3 + 2 * (N : ℝ) - Real.logb p r0 - k) =
      (p : ℝ) ^ (-(k : ℝ)) * (p : ℝ) ^ (((3 + 2 * N : ℕ)) : ℝ) / r0 := by
    rw [show 3 + 2 * (N : ℝ) - Real.logb p r0 - k =
        (((3 + 2 * N : ℕ)) : ℝ) + -(k : ℝ) - Real.logb p r0 by push_cast; ring,
      Real.rpow_sub hp0, Real.rpow_add hp0, Real.rpow_logb hp0 hp1.ne' hr0]
    ring
  rw [e1]
  apply div_le_div_of_nonneg_right _ hr0.le
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  exact_mod_cast (by omega : 3 + 2 * m0 ≤ 3 + 2 * N)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
