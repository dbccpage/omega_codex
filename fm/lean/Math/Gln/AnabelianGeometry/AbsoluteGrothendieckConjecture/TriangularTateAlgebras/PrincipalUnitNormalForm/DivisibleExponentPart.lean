import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.CoefficientRoots

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  (p : ℕ) [Fact p.Prime] {g : ℕ}

def a_D (w : TA K (Fin g)) (ep : ℝ) : TA K (Fin g) := w - largePDivisiblePart p w ep - (p : K) • a_b p w ep

theorem a_coeff_D (w : TA K (Fin g)) (ep : ℝ) (I : Fin g →₀ ℕ) :
    coeff I (a_D p w ep).val = coeff I w.val - coeff I (largePDivisiblePart p w ep).val -
      (p : K) * coeff I (a_b p w ep).val := by
  simp only [a_D, polyradiusTateAlgebra₂.val_sub, a_val_smul, map_sub, coeff_C_mul]

theorem a_D_bad (w : TA K (Fin g)) {ep : ℝ} (hep : 0 < ep) (L : Fin g →₀ ℕ) :
    ‖coeff (p • L) (a_D p w ep).val‖ ≤ max ep (‖(p : K)‖ * ‖a_b p w ep‖) ∧
      (p • L ∉ largeCoeffExponents p w ep → ‖coeff (p • L) (a_D p w ep).val‖ ≤ ep) := by
  have h1 : ‖coeff (p • L) w.val - coeff (p • L) (largePDivisiblePart p w ep).val‖ ≤ ep := by
    rw [coeff_smul_largePDivisiblePart]
    split_ifs with h
    · rw [sub_self, norm_zero]; exact hep.le
    · rw [sub_zero]; rw [a_mem_J p w hep] at h; exact not_lt.mp h
  have h2 : ‖(p : K) * coeff (p • L) (a_b p w ep).val‖ ≤ ‖(p : K)‖ * ‖a_b p w ep‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (a_coeff_le _ _) (norm_nonneg _)
  rw [a_coeff_D]
  refine ⟨(a_norm_sub_le _ _).trans (max_le_max h1 h2), fun hn => ?_⟩
  rw [a_coeff_b, if_neg hn, mul_zero, sub_zero]
  exact h1

theorem a_D_good (w : TA K (Fin g)) (ep : ℝ) {I : Fin g →₀ ℕ} (hI : ∀ L : Fin g →₀ ℕ, I ≠ p • L) :
    ‖coeff I (a_D p w ep).val - coeff I w.val‖ ≤ ‖(p : K)‖ * ‖a_b p w ep‖ := by
  rw [a_coeff_D, coeff_largePDivisiblePart_eq_zero p w ep hI]
  have e : coeff I w.val - 0 - (p : K) * coeff I (a_b p w ep).val - coeff I w.val =
      -((p : K) * coeff I (a_b p w ep).val) := by ring
  rw [e, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_left (a_coeff_le _ _) (norm_nonneg _)

theorem a_s_lt (w : TA K (Fin g)) (hw1 : ‖w‖ < 1) (ep : ℝ) : ‖a_b p w ep‖ < 1 :=
  (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).mp
    ((a_b_pow_le p w ep).trans_lt hw1)

theorem a_ps_le (w : TA K (Fin g)) (hwp : ‖(p : K)‖ ^ p ≤ ‖w‖ ^ (p - 1)) (ep : ℝ) :
    ‖(p : K)‖ * ‖a_b p w ep‖ ≤ ‖w‖ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    hp0).mp ?_
  rw [mul_pow, ← pow_sub_one_mul hp0 ‖w‖]
  exact mul_le_mul hwp (a_b_pow_le p w ep) (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg (norm_nonneg _) _)

theorem norm_largePDivisiblePart_le (w : TA K (Fin g)) (ep : ℝ) : ‖largePDivisiblePart p w ep‖ ≤ ‖w‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun I hI => ?_
  exact (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (a_m_le_b p w ep hI) _).trans
    (a_b_pow_le p w ep))

theorem a_D_le (w : TA K (Fin g)) (hwp : ‖(p : K)‖ ^ p ≤ ‖w‖ ^ (p - 1)) (ep : ℝ) :
    ‖a_D p w ep‖ ≤ ‖w‖ := by
  unfold a_D
  refine (a_norm_sub_le _ _).trans (max_le ?_ ?_)
  · exact (a_norm_sub_le _ _).trans (max_le le_rfl (norm_largePDivisiblePart_le p w ep))
  · rw [norm_smul]; exact a_ps_le p w hwp ep

end

end AbsoluteGrothendieck.UltrametricPolydiscs
