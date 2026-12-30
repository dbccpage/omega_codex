import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.NestedValuationRings

namespace PadicSections
namespace O

variable {F : Type*} [Field F]

theorem mem_valuationSubring_of_algebraic_relation {W V : ValuationSubring F} {L : Subfield F} (hWV : W ≤ V)
    (hag : ∀ e ∈ L, e ∈ W ↔ e ∈ V) {b : F} (n : ℕ) (c : ℕ → F) (hc : ∀ j, c j ∈ L)
    (hne : ∃ j ∈ Finset.range (n + 1), c j ≠ 0)
    (hsum : ∑ j ∈ Finset.range (n + 1), c j * b ^ j = 0) (hb : b ∈ V) : b ∈ W := by
  classical
  by_contra hbW
  have hβ : 1 < W.valuation b := by rw [← not_le, W.valuation_le_one_iff]; exact hbW
  have hβ0 : 0 < W.valuation b := zero_lt_one.trans hβ
  set s := Finset.range (n + 1) with hs
  obtain ⟨j0, hj0s, hj0⟩ := s.exists_max_image (fun j => W.valuation (c j)) ⟨0, by simp [hs]⟩
  set μ := W.valuation (c j0) with hμdef
  have hμ : 0 < μ := by
    obtain ⟨j, hj, hcj⟩ := hne
    exact (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcj)).trans_le (hj0 j hj)
  set J := s.filter (fun j => W.valuation (c j) = μ) with hJdef
  have hJ : J.Nonempty := ⟨j0, Finset.mem_filter.2 ⟨hj0s, rfl⟩⟩
  set jm := J.max' hJ with hjmdef
  have hjmJ : jm ∈ J := Finset.max'_mem J hJ
  have hjms : jm ∈ s := (Finset.mem_filter.1 hjmJ).1
  have hjmμ : W.valuation (c jm) = μ := (Finset.mem_filter.1 hjmJ).2
  have hcjm0 : c jm ≠ 0 := by
    intro h; rw [h, map_zero] at hjmμ; exact hμ.ne' hjmμ.symm
  have hT : W.valuation (c jm * b ^ jm) = μ * W.valuation b ^ jm := by
    rw [map_mul, map_pow, hjmμ]
  have hParameterPos : 0 < μ * W.valuation b ^ jm := mul_pos hμ (pow_pos hβ0 _)
  have key : ∀ j ∈ s.erase jm, W.valuation (c j * b ^ j) < μ * W.valuation b ^ jm := by
    intro j hj
    obtain ⟨hjne, hjs⟩ := Finset.mem_erase.1 hj
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · rw [map_mul, map_pow]
      calc W.valuation (c j) * W.valuation b ^ j ≤ μ * W.valuation b ^ j :=
            mul_le_mul_left (hj0 j hjs) _
        _ < μ * W.valuation b ^ jm := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hβ hlt) hμ
    · have hlt : W.valuation (c j) < μ := by
        refine lt_of_le_of_ne (hj0 j hjs) fun h => ?_
        have : j ∈ J := Finset.mem_filter.2 ⟨hjs, h⟩
        exact absurd (J.le_max' j this) (not_le.2 hgt)
      obtain ⟨m, rfl⟩ : ∃ m, j = jm + m := ⟨j - jm, by omega⟩
      set e := c (jm + m) / c jm with he
      have heL : e ∈ L := div_mem (hc _) (hc _)
      have heW : W.valuation e < 1 := by
        rw [he, map_div₀, hjmμ]
        exact (div_lt_one₀ hμ).2 hlt
      have heV := lt_of_agree hag heL heW
      have hbm : V.valuation (b ^ m) ≤ 1 := (V.valuation_le_one_iff _).2 (pow_mem hb m)
      have h1 : V.valuation (e * b ^ m) < 1 := by
        rw [map_mul]; exact mul_lt_one_of_lt_of_le heV hbm
      have h2 := valuation_lt_one_of_le_valuationSubring hWV h1
      have he2 : c (jm + m) * b ^ (jm + m) = (e * b ^ m) * (c jm * b ^ jm) := by
        rw [he, pow_add]; field_simp
      rw [he2, map_mul, hT]
      exact mul_lt_of_lt_one_left hParameterPos h2
  have hsplit := Finset.add_sum_erase s (fun j => c j * b ^ j) hjms
  rw [hsum] at hsplit
  have hEq : c jm * b ^ jm = -(∑ j ∈ s.erase jm, c j * b ^ j) := by
    rw [eq_neg_iff_add_eq_zero]; exact hsplit
  have hlt := Valuation.map_sum_lt W.valuation hParameterPos.ne' key
  rw [← Valuation.map_neg, ← hEq, hT] at hlt
  exact lt_irrefl _ hlt


theorem exists_valuation_eq_one_one_lt_of_not_le {V₁ V₂ : ValuationSubring F} (h : ¬ V₁ ≤ V₂) :
    ∃ w : F, V₁.valuation w = 1 ∧ 1 < V₂.valuation w := by
  obtain ⟨y, hy1, hy2⟩ := Set.not_subset.1 h
  have hy2' : 1 < V₂.valuation y := by rw [← not_le, V₂.valuation_le_one_iff]; exact hy2
  have hy1' : V₁.valuation y ≤ 1 := (V₁.valuation_le_one_iff _).2 hy1
  rcases hy1'.lt_or_eq with hlt | heq
  · refine ⟨y + 1, ?_, ?_⟩
    · rw [Valuation.map_add_eq_of_lt_right _ (by simpa using hlt), map_one]
    · rw [Valuation.map_add_eq_of_lt_left _ (by simpa using hy2')]; exact hy2'
  · exact ⟨y, heq, hy2'⟩

theorem exists_valuation_eq_one_lt_one_lt_one {V₁ V₂ V₃ : ValuationSubring F} (h12 : ¬ V₁ ≤ V₂) (h13 : ¬ V₁ ≤ V₃)
    {a : F} (ha2 : V₂.valuation a = 1) (ha3 : V₃.valuation a = 1)
    (ha1 : V₁.valuation (1 - a) = 1) :
    ∃ r : F, V₁.valuation r = 1 ∧ V₂.valuation r < 1 ∧ V₃.valuation r < 1 := by
  suffices hw : ∃ w : F, V₁.valuation w = 1 ∧ 1 < V₂.valuation w ∧ 1 < V₃.valuation w by
    obtain ⟨w, h1, h2, h3⟩ := hw
    refine ⟨w⁻¹, by rw [map_inv₀, h1, inv_one], ?_, ?_⟩
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h2
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h3
  obtain ⟨w₂, h21, h22⟩ := exists_valuation_eq_one_one_lt_of_not_le h12
  obtain ⟨w₃, h31, h33⟩ := exists_valuation_eq_one_one_lt_of_not_le h13
  by_cases hA : 1 < V₃.valuation w₂
  · exact ⟨w₂, h21, h22, hA⟩
  by_cases hB : 1 < V₂.valuation w₃
  · exact ⟨w₃, h31, hB, h33⟩
  push Not at hA hB
  have hv2 : ∀ b : F, V₂.valuation b = 1 → V₂.valuation (w₂ + b * w₃) = V₂.valuation w₂ := by
    intro b hb
    apply Valuation.map_add_eq_of_lt_left
    rw [map_mul, hb, one_mul]; exact hB.trans_lt h22
  have hv3 : ∀ b : F, V₃.valuation b = 1 → V₃.valuation (w₂ + b * w₃) = V₃.valuation w₃ := by
    intro b hb
    have hlt : V₃.valuation w₂ < V₃.valuation (b * w₃) := by
      rw [map_mul, hb, one_mul]; exact hA.trans_lt h33
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_mul, hb, one_mul]
  have hle : ∀ b : F, V₁.valuation b ≤ 1 → V₁.valuation (w₂ + b * w₃) ≤ 1 := by
    intro b hb
    refine (Valuation.map_add _ _ _).trans (max_le (le_of_eq h21) ?_)
    rw [map_mul, h31, mul_one]; exact hb
  have h1a : V₁.valuation a ≤ 1 := by
    have : a = 1 - (1 - a) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le (le_of_eq (map_one _)) (le_of_eq ha1))
  by_cases hC : V₁.valuation (w₂ + 1 * w₃) = 1
  · refine ⟨w₂ + 1 * w₃, hC, ?_, ?_⟩
    · rw [hv2 1 (map_one _)]; exact h22
    · rw [hv3 1 (map_one _)]; exact h33
  by_cases hD : V₁.valuation (w₂ + a * w₃) = 1
  · refine ⟨w₂ + a * w₃, hD, ?_, ?_⟩
    · rw [hv2 a ha2]; exact h22
    · rw [hv3 a ha3]; exact h33
  exfalso
  have hC' := lt_of_le_of_ne (hle 1 (le_of_eq (map_one _))) hC
  have hD' := lt_of_le_of_ne (hle a h1a) hD
  have hdiff : (w₂ + 1 * w₃) - (w₂ + a * w₃) = (1 - a) * w₃ := by ring
  have h5 : V₁.valuation ((w₂ + 1 * w₃) - (w₂ + a * w₃)) < 1 :=
    (Valuation.map_sub _ _ _).trans_lt (max_lt hC' hD')
  rw [hdiff, map_mul, ha1, h31, one_mul] at h5
  exact lt_irrefl _ h5

end O
end PadicSections
