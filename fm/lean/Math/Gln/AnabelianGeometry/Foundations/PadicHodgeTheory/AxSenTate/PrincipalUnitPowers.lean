import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.MatrixBinomial
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem AxV_B_binom {l : ℕ} [Fact l.Prime] (u : ℂ_[l]) {ε : ℝ} (hu : ‖u‖ ≤ ε) (h1 : ε ≤ 1) (a : ℕ) :
    ‖(1 + u) ^ a - 1 - (a : ℂ_[l]) * u‖ ≤ ε ^ 2 := by
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hu
  have h1u : ‖1 + u‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (by simp) (hu.trans h1))
  induction a with
  | zero => simp; positivity
  | succ a ih =>
    have e : (1 + u) ^ (a + 1) - 1 - ((a + 1 : ℕ) : ℂ_[l]) * u =
        (1 + u) * ((1 + u) ^ a - 1 - (a : ℂ_[l]) * u) + (a : ℂ_[l]) * (u * u) := by push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖1 + u‖ * ‖(1 + u) ^ a - 1 - (a : ℂ_[l]) * u‖ ≤ 1 * ε ^ 2 :=
            mul_le_mul h1u ih (norm_nonneg _) zero_le_one
        _ = ε ^ 2 := one_mul _
    · rw [norm_mul, norm_mul, sq]
      calc ‖(a : ℂ_[l])‖ * (‖u‖ * ‖u‖) ≤ 1 * (ε * ε) :=
            mul_le_mul (T6_A_normNat a) (mul_le_mul hu hu (norm_nonneg _) h0)
              (by positivity) zero_le_one
        _ = ε * ε := one_mul _

theorem AxV_B_step {l : ℕ} [Fact l.Prime] (u : ℂ_[l]) {ε : ℝ} (hu : ‖u‖ ≤ ε) (h1 : ε ≤ 1) :
    ‖(1 + u) ^ l - 1‖ ≤ ε * max ((l : ℝ)⁻¹) ε := by
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hu
  have e : (1 + u) ^ l - 1 = ((1 + u) ^ l - 1 - (l : ℂ_[l]) * u) + (l : ℂ_[l]) * u := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (AxV_B_binom u hu h1 l).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
  · rw [norm_mul, T6_A_normL, mul_comm]
    exact mul_le_mul hu (le_max_left _ _) (by positivity) h0

theorem AxV_B_iter {l : ℕ} [Fact l.Prime] (u : ℂ_[l]) {ε : ℝ} (hu : ‖u‖ ≤ ε) (h1 : ε ≤ 1) (i : ℕ) :
    ‖(1 + u) ^ (l ^ i) - 1‖ ≤ ε * max ((l : ℝ)⁻¹) ε ^ i := by
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hu
  have hl1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have hs0 : 0 ≤ max ((l : ℝ)⁻¹) ε := le_max_of_le_right h0
  have hs1 : max ((l : ℝ)⁻¹) ε ≤ 1 := max_le hl1 h1
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    set v := (1 + u) ^ (l ^ i) - 1 with hv
    have hvs : (1 + u) ^ (l ^ (i + 1)) = (1 + v) ^ l := by rw [hv, pow_succ, pow_mul]; ring
    have hsi : ε * max ((l : ℝ)⁻¹) ε ^ i ≤ ε := mul_le_of_le_one_right h0 (pow_le_one₀ hs0 hs1)
    rw [hvs]
    refine (AxV_B_step v ih (hsi.trans h1)).trans ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hsi) (mul_nonneg h0 (pow_nonneg hs0 _))

end PadicSections.G.SectionDatumSenTheory
