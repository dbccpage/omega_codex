import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

theorem T7_Z_gamma (hG1 : G1) (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) :
    ∃ N1 : ℕ, ∀ ν ≥ N1, ∃ γ : Au l, IsIsometryFixingField k γ ∧ ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹ := by
  obtain ⟨_, hsurj, hopen⟩ := hG1 l
  obtain ⟨N1, hN1⟩ := hopen k
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  refine ⟨max N1 1, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hnp : ‖(l : ℤ_[l]) ^ ν‖ = ((l : ℝ) ^ ν)⁻¹ := by
    rw [PadicInt.norm_p_pow, _root_.zpow_neg, zpow_natCast]
  have hlt : ‖(l : ℤ_[l]) ^ ν‖ < 1 := by
    rw [hnp]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hl1 (by omega))
  have hu : IsUnit (1 + (l : ℤ_[l]) ^ ν) := by
    rw [PadicInt.isUnit_iff]
    apply le_antisymm
    · refine (PadicInt.nonarchimedean _ _).trans ?_
      rw [norm_one]; exact max_le le_rfl hlt.le
    · have h1 : ‖(1 : ℤ_[l])‖ ≤ max ‖1 + (l : ℤ_[l]) ^ ν‖ ‖-((l : ℤ_[l]) ^ ν)‖ := by
        have := PadicInt.nonarchimedean (1 + (l : ℤ_[l]) ^ ν) (-((l : ℤ_[l]) ^ ν))
        simpa using this
      rw [norm_one, norm_neg] at h1
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hlt)
  obtain ⟨σ, hσiso, hσchi⟩ := hsurj hu.unit
  have hchi : chi σ - 1 = zc ((l : ℤ_[l]) ^ ν) := by
    rw [hσchi, IsUnit.unit_spec, map_add, map_one]; ring
  have hnorm : ‖chi σ - 1‖ = ((l : ℝ) ^ ν)⁻¹ := by
    rw [hchi, norm_padicInt_coe_padicComplex, hnp]
  have hle : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N1)⁻¹ := by
    rw [hnorm]
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hl1.le (le_trans (le_max_left _ _) hν))
  obtain ⟨τ, hτ, hτchi⟩ := hN1 σ hσiso hle
  exact ⟨τ, hτ, by rw [hτchi, hnorm]⟩

theorem prime_rpow_div_le_sq (l : ℕ) [Fact l.Prime] (ν : ℕ) (hν : 1 ≤ ν) :
    (l : ℝ) ^ (((l : ℝ) ^ ν + 2) / (l : ℝ) ^ ν) ≤ (l : ℝ) ^ (2 : ℝ) := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hlν : (2 : ℝ) ≤ (l : ℝ) ^ ν := le_trans hl2 (le_self_pow₀ (by linarith) (by omega))
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem T7_Z_move {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (σ : Au l) (hσ : Iso σ)
    (V : Matrix n n ℂ_[l]) (v : n → ℂ_[l]) (r : ℝ) (hV : EntriesNormLe₁₆ (V - 1) r)
    (h : V *ᵥ (fun i => σ (v i)) = v) : ∀ i, ‖σ (v i) - v i‖ ≤ r * ∑ j, ‖v j‖ := by
  intro i
  have e : v i - σ (v i) = ∑ j, (V - 1) i j * σ (v j) := by
    have := congrFun h i
    rw [Matrix.mulVec, dotProduct] at this
    nth_rewrite 1 [← this]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [norm_sub_rev, e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, hσ]
  exact mul_le_mul_of_nonneg_right (hV i j) (norm_nonneg _)

end PadicSections.G.SectionDatumSenTheory
