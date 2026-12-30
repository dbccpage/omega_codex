import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.PrimitiveRootNorm
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_B_nu {l : ℕ} [Fact l.Prime] {π : ℂ_[l]} {φ : ℕ} (hφ : 0 < φ)
    (hν : ‖π‖ ^ φ = (l : ℝ)⁻¹) : 0 < ‖π‖ ∧ ‖π‖ < 1 := by
  have hl := (Fact.out : l.Prime)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  have h0 : ‖π‖ ≠ 0 := by
    intro h; rw [h, zero_pow hφ.ne'] at hν
    exact (inv_pos.2 (by linarith : (0:ℝ) < l)).ne' hν.symm
  refine ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0), ?_⟩
  have : ‖π‖ ^ φ < 1 := by rw [hν]; exact inv_lt_one_of_one_lt₀ hl1
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hφ.ne').1 this

theorem norm_algebraMap_eq_norm_zpow_valuation {l : ℕ} [Fact l.Prime] {π : ℂ_[l]} {φ : ℕ} (hφ : 0 < φ)
    (hν : ‖π‖ ^ φ = (l : ℝ)⁻¹) {c : ℚ_[l]} (hc : c ≠ 0) :
    ‖algebraMap ℚ_[l] ℂ_[l] c‖ = ‖π‖ ^ ((φ : ℤ) * c.valuation) := by
  rw [show ‖algebraMap ℚ_[l] ℂ_[l] c‖ = ‖c‖ from PadicComplex.norm_extends' l c,
    Padic.norm_eq_zpow_neg_valuation hc, zpow_mul,
    zpow_natCast, hν, inv_zpow']

theorem G1_B_sum {l : ℕ} [Fact l.Prime] {π : ℂ_[l]} {φ : ℕ} (hφ : 0 < φ)
    (hν : ‖π‖ ^ φ = (l : ℝ)⁻¹) (c : Fin φ → ℚ_[l]) (hc : c ≠ 0) :
    ∃ e : ℤ, ‖∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * π ^ (i : ℕ)‖ = ‖π‖ ^ e := by
  obtain ⟨hν0, hν1⟩ := G1_B_nu hφ hν
  set E : Fin φ → ℤ := fun i => (φ : ℤ) * (c i).valuation + (i : ℕ) with hE
  set t : Fin φ → ℂ_[l] := fun i => algebraMap ℚ_[l] ℂ_[l] (c i) * π ^ (i : ℕ) with ht
  have tn : ∀ i, c i ≠ 0 → ‖t i‖ = ‖π‖ ^ E i := fun i hi => by
    simp only [ht, hE, norm_mul, norm_pow, norm_algebraMap_eq_norm_zpow_valuation hφ hν hi]
    rw [zpow_add₀ hν0.ne', zpow_natCast]
  have t0 : ∀ i, c i = 0 → t i = 0 := fun i hi => by simp [ht, hi]
  have Einj : ∀ i j, E i = E j → i = j := fun i j h => by
    have hi : (E i) % (φ : ℤ) = ((i : ℕ) : ℤ) := by
      simp only [hE]; rw [Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)
    have hj : (E j) % (φ : ℤ) = ((j : ℕ) : ℤ) := by
      simp only [hE]; rw [Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)
    rw [h, hj] at hi; exact Fin.ext (by exact_mod_cast hi.symm)
  set S := Finset.univ.filter (fun i => c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hc (funext fun i => by simpa using h (Finset.mem_univ i))
  obtain ⟨i0, hi0S, hmin⟩ := Finset.exists_min_image S E hSne
  have hi0 : c i0 ≠ 0 := (Finset.mem_filter.1 hi0S).2
  refine ⟨E i0, ?_⟩
  have hlt : ∀ j, j ≠ i0 → ‖t j‖ < ‖t i0‖ := fun j hj => by
    rw [tn i0 hi0]
    by_cases hcj : c j = 0
    · rw [t0 j hcj, norm_zero]; exact zpow_pos hν0 _
    · rw [tn j hcj]
      have hle := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩)
      have hne : E i0 ≠ E j := fun h => hj (Einj _ _ h).symm
      exact zpow_lt_zpow_right_of_lt_one₀ hν0 hν1 (lt_of_le_of_ne hle hne)
  have hrest : ‖∑ j ∈ Finset.univ.erase i0, t j‖ < ‖t i0‖ := by
    rcases (Finset.univ.erase i0).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty, norm_zero, tn i0 hi0]; exact zpow_pos hν0 _
    · obtain ⟨j, hj, hjle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h t
      exact lt_of_le_of_lt hjle (hlt j (Finset.ne_of_mem_erase hj))
  show ‖∑ i, t i‖ = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne', max_eq_left hrest.le, tn i0 hi0]

theorem linearIndependent_uniformizer_pow {l : ℕ} [Fact l.Prime] {π : ℂ_[l]} {φ : ℕ} (hφ : 0 < φ)
    (hν : ‖π‖ ^ φ = (l : ℝ)⁻¹) : LinearIndependent ℚ_[l] (fun i : Fin φ => π ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hgne : g ≠ 0 := fun h0 => hi (by simp [h0])
  obtain ⟨e, he⟩ := G1_B_sum hφ hν g hgne
  simp only [Algebra.smul_def] at hg
  rw [hg, norm_zero] at he
  exact (zpow_pos (G1_B_nu hφ hν).1 e).ne' he.symm

end PadicSections.G.SectionDatumSenTheory
