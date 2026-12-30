import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.ValueGroup
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.PrincipalUnitPowers
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem AxV_C_axV_of (hAx : AxLemma₄) : AxV := by
  intro l _ k ρ hρ
  obtain ⟨c, hc⟩ := hAx l
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl : (0 : ℝ) < l := by linarith
  have hε1 : max ρ (1 / 2 : ℝ) < 1 := max_lt hρ (by norm_num)
  have hε0 : (0 : ℝ) < max ρ (1 / 2 : ℝ) := lt_max_of_lt_right (by norm_num)
  have hs1 : max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) < 1 := max_lt (inv_lt_one_of_one_lt₀ hl1) hε1
  have hs0 : (0 : ℝ) < max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) := lt_max_of_lt_right hε0
  have hC0 : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  have hCε : 0 < max c 1 * max ρ (1 / 2 : ℝ) := mul_pos hC0 hε0
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hCε) hs1
  have hkey : max c 1 * max ρ (1 / 2 : ℝ) * max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) ^ i < 1 := by
    have := mul_lt_mul_of_pos_left hi hCε
    rwa [mul_inv_cancel₀ hCε.ne'] at this
  haveI : FiniteDimensional ℚ_[l] k.1 := k.2
  have hK : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite _ _
  have hD0 : 0 < Module.finrank ℚ_[l] k.1 := Module.finrank_pos
  have hn0 : 0 < l ^ i := pow_pos (Fact.out : l.Prime).pos i
  refine ⟨l ^ i * Module.finrank ℚ_[l] k.1, Nat.mul_pos hn0 hD0, ?_⟩
  intro y hy0 hH
  have hx0 : y ^ (l ^ i) ≠ 0 := pow_ne_zero _ hy0
  have hxpos : 0 < ‖y ^ (l ^ i)‖ := norm_pos_iff.mpr hx0
  have hΔ : 0 < max ρ (1 / 2 : ℝ) * max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) ^ i * ‖y ^ (l ^ i)‖ := by
    positivity
  have hHx : ∀ σ : Au l, Iso σ → (∀ a ∈ k.1, σ a = a) → ‖σ (y ^ (l ^ i)) - y ^ (l ^ i)‖ ≤
      max ρ (1 / 2 : ℝ) * max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) ^ i * ‖y ^ (l ^ i)‖ := by
    intro σ hσ hk
    have hG : IsIsometryFixingField k σ := ⟨hσ, hk⟩
    have hu : ‖(σ y - y) / y‖ ≤ max ρ (1 / 2 : ℝ) := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hy0)]
      exact (hH σ hG).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hσy : σ y = y * (1 + (σ y - y) / y) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hy0]; ring
    have e : σ (y ^ (l ^ i)) - y ^ (l ^ i) = y ^ (l ^ i) * ((1 + (σ y - y) / y) ^ (l ^ i) - 1) := by
      generalize (σ y - y) / y = u at hσy ⊢
      rw [map_pow, hσy, mul_pow]; ring
    rw [e, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (AxV_B_iter _ hu hε1.le i) (norm_nonneg _)
  obtain ⟨a, ha, hxa⟩ := hc k.1 hK _ _ hΔ hHx
  have hlt : ‖y ^ (l ^ i) - a‖ < ‖y ^ (l ^ i)‖ := by
    calc ‖y ^ (l ^ i) - a‖ ≤ c * (max ρ (1 / 2 : ℝ) * max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) ^ i * ‖y ^ (l ^ i)‖) := hxa
      _ ≤ max c 1 * (max ρ (1 / 2 : ℝ) * max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) ^ i * ‖y ^ (l ^ i)‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ.le
      _ = (max c 1 * max ρ (1 / 2 : ℝ) * max ((l : ℝ)⁻¹) (max ρ (1 / 2 : ℝ)) ^ i) * ‖y ^ (l ^ i)‖ := by ring
      _ < 1 * ‖y ^ (l ^ i)‖ := mul_lt_mul_of_pos_right hkey hxpos
      _ = ‖y ^ (l ^ i)‖ := one_mul _
  have hax : ‖a‖ = ‖y ^ (l ^ i)‖ := by
    apply le_antisymm
    · have e1 : a = y ^ (l ^ i) + (a - y ^ (l ^ i)) := by ring
      rw [e1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_sub_rev]; exact hlt.le))
    · have e2 : y ^ (l ^ i) = a + (y ^ (l ^ i) - a) := by ring
      have h2 := IsUltrametricDist.norm_add_le_max a (y ^ (l ^ i) - a)
      rw [← e2] at h2
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hlt)
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at hax; linarith
  obtain ⟨z, hz⟩ := AxV_A_norm k a ha ha0
  refine ⟨z, ?_⟩
  have hyn : ‖y‖ ^ (l ^ i) = (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k.1 : ℝ)) := by
    rw [← norm_pow, ← hax, hz]
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg y) hn0.ne', hyn, ← Real.rpow_mul hl.le]
  congr 1
  push_cast
  field_simp

end PadicSections.G.SectionDatumSenTheory
