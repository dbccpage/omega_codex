import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part01
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.PowerMinusOneUnit
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem exists_norm_eq_zpow_of_finite_extension {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    (∀ a ∈ k.1, ‖a‖ < 1 → ‖a‖ ≤ ρ) ∧ ∀ a ∈ k.1, a ≠ 0 → ∃ i : ℤ, ‖a‖ = ρ ^ i := by
  obtain ⟨ϖ, f, hU⟩ := exists_Uf_even_power k
  refine ⟨‖(ϖ : ℂ_[l])‖, norm_pos_iff.2 (fun h => hU.1 (Subtype.ext h)), hU.2.1,
    fun a ha h => (hU.2.2.2 a ha).1 h, ?_⟩
  intro a ha ha0
  exact PadicSections.G.PadicUnitPowSubOne.exists_norm_eq_norm_uniformizer_zpow k ϖ _ hU a ha ha0

theorem exists_leading_term_of_bounded {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (a : ℤ → ℂ_[l]) (hk : ∀ n, a n ∈ k.1)
    (hB : ∃ B : ℝ, ∀ n, ‖a n‖ ≤ B) (ht : Tendsto a atBot (nhds 0)) (h0 : a ≠ 0) :
    ∃ i0, a i0 ≠ 0 ∧ (∀ i, ‖a i‖ ≤ ‖a i0‖) ∧ (∀ i < i0, ‖a i‖ < ‖a i0‖) := by
  obtain ⟨ρ, hρ0, hρ1, -, hpow⟩ := exists_norm_eq_zpow_of_finite_extension k
  obtain ⟨B, hB⟩ := hB
  obtain ⟨i1, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (funext h)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B < ρ⁻¹ ^ N := pow_unbounded_of_one_lt B ((one_lt_inv₀ hρ0).2 hρ1)
  have hbdd : ∃ b : ℤ, ∀ m : ℤ, (∃ i, a i ≠ 0 ∧ ‖a i‖ = ρ ^ m) → b ≤ m := by
    refine ⟨-(N : ℤ), ?_⟩
    rintro m ⟨i, -, he⟩
    by_contra hlt
    push_neg at hlt
    have h1 : ρ⁻¹ ^ N ≤ ρ ^ m := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le hlt.le
    have h2 := hB i
    rw [he] at h2
    linarith
  obtain ⟨e1, he1⟩ := hpow (a i1) (hk i1) hi1
  obtain ⟨m0, ⟨i0', hi0', he0⟩, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨e1, i1, hi1, he1⟩
  have hMx : 0 < ρ ^ m0 := zpow_pos hρ0 m0
  have hle : ∀ i, ‖a i‖ ≤ ρ ^ m0 := by
    intro i
    by_cases hi : a i = 0
    · rw [hi, norm_zero]; exact hMx.le
    · obtain ⟨e, he⟩ := hpow (a i) (hk i) hi
      rw [he]
      exact zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (hmin e ⟨i, hi, he⟩)
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℂ_[l]) hMx)
  obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 hev
  have hbdd2 : ∃ b' : ℤ, ∀ i : ℤ, ‖a i‖ = ρ ^ m0 → b' ≤ i := by
    refine ⟨b, fun i hi => ?_⟩
    by_contra hlt
    push_neg at hlt
    have := hb i hlt.le
    rw [dist_zero_right, hi] at this
    exact lt_irrefl _ this
  obtain ⟨i0, hi0, hmin2⟩ := Int.exists_least_of_bdd hbdd2 ⟨i0', he0⟩
  refine ⟨i0, ?_, ?_, ?_⟩
  · intro h; rw [h, norm_zero] at hi0; exact hMx.ne' hi0.symm
  · intro i; rw [hi0]; exact hle i
  · intro i hi
    rw [hi0]
    refine lt_of_le_of_ne (hle i) (fun h => ?_)
    exact absurd (hmin2 i h) (not_le.2 hi)

theorem exists_leading_term_with_gap {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (a : ℤ → ℂ_[l]), (∀ n, a n ∈ k.1) → (∃ B : ℝ, ∀ n, ‖a n‖ ≤ B) → Tendsto a atBot (nhds 0) → a ≠ 0 →
    ∃ i0, a i0 ≠ 0 ∧ (∀ i, ‖a i‖ ≤ ‖a i0‖) ∧ (∀ i < i0, ‖a i‖ ≤ ρ * ‖a i0‖) := by
  obtain ⟨ρ, hρ0, hρ1, hgap, -⟩ := exists_norm_eq_zpow_of_finite_extension k
  refine ⟨ρ, hρ0.le, hρ1, fun a hk hB ht h0 => ?_⟩
  obtain ⟨i0, h1, h2, h3⟩ := exists_leading_term_of_bounded k a hk hB ht h0
  refine ⟨i0, h1, h2, fun i hi => ?_⟩
  have hp : 0 < ‖a i0‖ := norm_pos_iff.2 h1
  have hq : ‖a i / a i0‖ < 1 := by
    rw [norm_div, div_lt_one hp]; exact h3 i hi
  have := hgap _ (k.1.div_mem (hk i) (hk i0)) hq
  rw [norm_div, div_le_iff₀ hp] at this
  exact this
end PadicSections.G.LocalCurveModels
