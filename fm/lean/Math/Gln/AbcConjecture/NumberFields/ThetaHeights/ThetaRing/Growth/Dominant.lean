module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.DominantTerm
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.FiniteFourierTransform
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.HolomorphicRing
import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.Defs
import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem exists_le_norm_thetaConstant_of_analyticGood {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : AnalyticGood g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → ∃ a : Characteristic g M, 1 / 2 ≤ ‖thetaConstant M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / detDenom g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_detDenom g)
  have hC : ClassMomentGood g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have hθ0 : thetaTerm τ 0 (0 : Fin g → ℝ) = 1 := by simp [thetaTerm]
  have hw0 : monomialWeight 0 (0 : Fin g → ℝ) = 1 := by simp [monomialWeight]
  rw [hu, hθ0, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have hcm : 1 / 2 ≤ ‖classMoment 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (classMoment 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, hcl⟩ := exists_classMoment_eq_sum_levelMoment hM (0 : Fin g → ℤ)
  have hsum := hcl 0 τ hτ.1 0
  rw [hu] at hsum
  have hlev : ∀ c, levelMoment 0 M τ 0 c = thetaConstant M τ c := fun c => by
    rw [thetaConstant]
    exact (thetaFunction_eq_levelMoment M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖thetaConstant M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖classMoment 0 M τ 0 0‖ := hcm
    _ = ‖∑ c, l c * thetaConstant M τ c‖ := by simp only [hsum, hlev]
    _ ≤ ∑ c, ‖l c‖ * ‖thetaConstant M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖thetaConstant M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖thetaConstant M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖thetaConstant M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖thetaConstant M τ c₀‖ := one_mul _

theorem exists_le_norm_thetaConstant (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
      ∃ a : Characteristic g M, c₀ ≤ ‖thetaConstant M τ a‖ := by
  obtain ⟨M₀, hM₀⟩ := exists_analyticGood g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM hM0 =>
    exists_le_norm_thetaConstant_of_analyticGood hM0 (hM₀ M hM)⟩

end AbcNumberFields.ThetaHeights
