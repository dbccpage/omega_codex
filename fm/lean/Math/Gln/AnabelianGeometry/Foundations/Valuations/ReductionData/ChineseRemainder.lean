import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.SeparatingElement

namespace PadicSections
namespace G

theorem valuationRingsChineseRemainder_holds : ValuationRingsChineseRemainder := by
  intro L _ ι _ _ W hW i y hy
  obtain ⟨x, hx1, hx2⟩ := exists_valuation_lt_one_forall_one_lt W hW i (Finset.univ.erase i) (by simp)
  have hx2' : ∀ j, j ≠ i → 1 < (W j).valuation x := fun j hj => hx2 j (by simp [hj])
  have hyv : (W i).valuation y ≤ 1 := ((W i).valuation_le_one_iff y).mpr hy
  have hph : ∀ j (k k' : ℕ),
      (j ≠ i ∧ (W j).valuation x ^ (k + 1) * (W j).valuation y = 1) →
      (j ≠ i ∧ (W j).valuation x ^ (k' + 1) * (W j).valuation y = 1) → k = k' := by
    rintro j k k' ⟨hj, e1⟩ ⟨-, e2⟩
    have hy0 : (W j).valuation y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e1; exact zero_ne_one e1
    have := pow_right_inj_of_one_lt _ (hx2' j hj) (mul_right_cancel₀ hy0 (e1.trans e2.symm))
    omega
  obtain ⟨k, hk⟩ := exists_nat_avoiding_of_unique_per_index
    (fun j (k : ℕ) => j ≠ i ∧ (W j).valuation x ^ (k + 1) * (W j).valuation y = 1) hph
  set X := x ^ (k + 1) with hXdef
  have hX1 : (W i).valuation X < 1 := by
    rw [hXdef, map_pow]; exact pow_lt_one₀ zero_le hx1 (by omega)
  have hX2 : ∀ j, j ≠ i → 1 < (W j).valuation X := by
    intro j hj; rw [hXdef, map_pow]; exact one_lt_pow₀ (hx2' j hj) (by omega)
  have hXy : ∀ j, j ≠ i → (W j).valuation (X * y) ≠ 1 := by
    intro j hj e; apply hk j; refine ⟨hj, ?_⟩; rw [← map_pow, ← map_mul]; exact e
  set D := 1 + X * y with hD
  set E := 1 + x with hE
  have hXyi : (W i).valuation (X * y) < 1 := by
    rw [map_mul]; calc (W i).valuation X * (W i).valuation y ≤ (W i).valuation X * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hX1
  have hDi : (W i).valuation D = 1 := Valuation.map_one_add_of_lt _ hXyi
  have hEi : (W i).valuation E = 1 := Valuation.map_one_add_of_lt _ hx1
  have hDj : ∀ j, j ≠ i → (W j).valuation y ≤ (W j).valuation D ∧ 1 ≤ (W j).valuation D := by
    intro j hj
    have hd : (W j).valuation 1 ≠ (W j).valuation (X * y) := by rw [map_one]; exact (hXy j hj).symm
    rw [hD, Valuation.map_add_of_distinct_val _ hd, map_one]
    refine ⟨?_, le_max_left _ _⟩
    rcases le_or_gt ((W j).valuation y) 1 with h | h
    · exact le_trans h (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      exact le_mul_of_one_le_left' (le_of_lt (hX2 j hj))
  have hEj : ∀ j, j ≠ i → (W j).valuation E = (W j).valuation x := by
    intro j hj
    have hd : (W j).valuation 1 ≠ (W j).valuation x := by rw [map_one]; exact ne_of_lt (hx2' j hj)
    rw [hE, Valuation.map_add_of_distinct_val _ hd, map_one]
    exact max_eq_right (le_of_lt (hx2' j hj))
  have hD0 : D ≠ 0 := by intro h0; rw [h0, map_zero] at hDi; exact zero_ne_one hDi
  have hE0 : E ≠ 0 := by intro h0; rw [h0, map_zero] at hEi; exact zero_ne_one hEi
  have key : ∀ j (a d : (W j).ValueGroup), a ≤ d → d ≠ 0 → a * d⁻¹ ≤ 1 := by
    intro j a d h hd
    calc a * d⁻¹ ≤ d * d⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hd
  have hbj : ∀ j, j ≠ i → (W j).valuation (y * D⁻¹ * E⁻¹) < 1 := by
    intro j hj
    have hvD : (W j).valuation D ≠ 0 := (map_ne_zero _).mpr hD0
    rw [map_mul, map_mul, map_inv₀, map_inv₀, hEj j hj]
    have h1 := key j _ _ (hDj j hj).1 hvD
    calc (W j).valuation y * ((W j).valuation D)⁻¹ * ((W j).valuation x)⁻¹
        ≤ 1 * ((W j).valuation x)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ (hx2' j hj)
  have hb : y * D⁻¹ * E⁻¹ - y = y * (-(X * y + x + X * y * x)) * D⁻¹ * E⁻¹ := by
    field_simp
    rw [hD, hE]; ring
  refine ⟨y * D⁻¹ * E⁻¹, ?_, ?_, hbj⟩
  · intro j
    rw [← (W j).valuation_le_one_iff]
    by_cases hj : j = i
    · subst hj
      rw [map_mul, map_mul, map_inv₀, map_inv₀, hDi, hEi, inv_one, mul_one, mul_one]; exact hyv
    · exact le_of_lt (hbj j hj)
  · rw [hb, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, hDi, hEi, inv_one, mul_one, mul_one,
      Valuation.map_neg]
    have h3 : (W i).valuation (X * y + x + X * y * x) < 1 := by
      apply Valuation.map_add_lt
      · exact Valuation.map_add_lt _ hXyi hx1
      · rw [map_mul]
        calc (W i).valuation (X * y) * (W i).valuation x ≤ 1 * (W i).valuation x :=
              by gcongr
          _ < 1 := by rw [one_mul]; exact hx1
    calc (W i).valuation y * (W i).valuation (X * y + x + X * y * x)
        ≤ 1 * (W i).valuation (X * y + x + X * y * x) := by gcongr
      _ < 1 := by rw [one_mul]; exact h3

end G
end PadicSections
