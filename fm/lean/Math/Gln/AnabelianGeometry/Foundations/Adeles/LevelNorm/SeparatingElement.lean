import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.WeakApproximation

namespace PadicSections
namespace G

open Classical

variable {L : Type} [Field L]

theorem exists_one_lt_valuation_and_valuation_lt_one {τ : L} (S : Finset (ValuationSubring L))
    (hU : ∀ A ∈ S, isDVRWithUniformizer A τ) (O₁ : ValuationSubring L) (h₁ : O₁ ∈ S)
    (T : Finset (ValuationSubring L)) (hT : T ⊆ S) (hT1 : O₁ ∉ T) :
    ∃ z : L, 1 < O₁.valuation z ∧ ∀ B ∈ T, B.valuation z < 1 := by
  induction T using Finset.induction_on with
  | empty =>
    have hτ := uniformizer_ne_zero_of_isDVRWithUniformizer (hU O₁ h₁)
    refine ⟨τ⁻¹, ?_, by simp⟩
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero hτ), inv_inv]
    exact (hU O₁ h₁).2.1
  | insert B T hBT ih =>
    have hBS : B ∈ S := hT (Finset.mem_insert_self _ _)
    have hB1 : O₁ ≠ B := fun h => hT1 (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨w, hw1, hwT⟩ := ih (fun C hC => hT (Finset.mem_insert_of_mem hC))
      (fun h => hT1 (Finset.mem_insert_of_mem h))
    obtain ⟨y, hy1, hyB⟩ := exists_one_lt_valuation_and_valuation_lt_one₃ (hU O₁ h₁) (hU B hBS) hB1
    obtain ⟨R, hR⟩ := exists_uniform_bound_of_finset T
      (fun C r => C.valuation (w ^ r * y) < 1)
      (fun C hC => eventually_valuation_pow_mul_lt_one₃ (hU C (hT (Finset.mem_insert_of_mem hC)))
        w y (hwT C hC))
    rcases lt_trichotomy (B.valuation w) 1 with hBw | hBw | hBw
    · refine ⟨w, hw1, fun C hC => ?_⟩
      rcases Finset.mem_insert.1 hC with rfl | hC
      · exact hBw
      · exact hwT C hC
    · refine ⟨w ^ R * y, ?_, fun C hC => ?_⟩
      · rw [map_mul, map_pow]
        calc (1 : O₁.ValueGroup) < O₁.valuation y := hy1
          _ = 1 * O₁.valuation y := (one_mul _).symm
          _ ≤ O₁.valuation w ^ R * O₁.valuation y := mul_le_mul_left (one_le_pow₀ hw1.le) _
      · rcases Finset.mem_insert.1 hC with rfl | hC
        · rw [map_mul, map_pow, hBw, one_pow, one_mul]; exact hyB
        · exact hR C hC R le_rfl
    · set r := max R 1 with hr
      have hr1 : 1 ≤ r := le_max_right _ _
      have hrR : R ≤ r := le_max_left _ _
      refine ⟨w ^ r * y * (1 + w ^ r)⁻¹, ?_, fun C hC => ?_⟩
      · have hp : 1 < O₁.valuation (w ^ r) := by
          rw [map_pow]; exact one_lt_pow₀ hw1 (by omega)
        have hq : O₁.valuation (1 + w ^ r) = O₁.valuation (w ^ r) :=
          Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hp)
        have h0 : O₁.valuation (w ^ r) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
        rw [map_mul, map_mul, Valuation.map_inv, hq, mul_comm (O₁.valuation (w ^ r)), mul_assoc,
          mul_inv_cancel₀ h0, mul_one]
        exact hy1
      · rcases Finset.mem_insert.1 hC with rfl | hC
        · have hp : 1 < C.valuation (w ^ r) := by
            rw [map_pow]; exact one_lt_pow₀ hBw (by omega)
          have hq : C.valuation (1 + w ^ r) = C.valuation (w ^ r) :=
            Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hp)
          have h0 : C.valuation (w ^ r) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
          rw [map_mul, map_mul, Valuation.map_inv, hq, mul_comm (C.valuation (w ^ r)), mul_assoc,
            mul_inv_cancel₀ h0, mul_one]
          exact hyB
        · have hp : C.valuation (w ^ r) < 1 := by
            rw [map_pow]; exact pow_lt_one₀ zero_le (hwT C hC) (by omega)
          have hq : C.valuation (1 + w ^ r) = 1 := Valuation.map_one_add_of_lt _ hp
          rw [map_mul, Valuation.map_inv, hq, inv_one, mul_one]
          exact hR C hC r hrR

theorem exists_valuation_sub_one_lt_one_and_valuation_lt_one {τ : L} (S : Finset (ValuationSubring L))
    (hU : ∀ A ∈ S, isDVRWithUniformizer A τ) (O₁ : ValuationSubring L) (h₁ : O₁ ∈ S) :
    ∃ e : L, O₁.valuation (e - 1) < 1 ∧ ∀ B ∈ S, B ≠ O₁ → B.valuation e < 1 := by
  obtain ⟨z, hz1, hzT⟩ := exists_one_lt_valuation_and_valuation_lt_one S hU O₁ h₁ (S.erase O₁) (Finset.erase_subset _ _)
    (Finset.notMem_erase _ _)
  have hq : O₁.valuation (1 + z) = O₁.valuation z :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hz1)
  have hz0 : 1 + z ≠ 0 := by
    intro h; rw [h, map_zero] at hq; rw [← hq] at hz1; exact absurd hz1 (by simp)
  refine ⟨z * (1 + z)⁻¹, ?_, fun B hB hB1 => ?_⟩
  · have : z * (1 + z)⁻¹ - 1 = -(1 + z)⁻¹ := by field_simp; ring
    rw [this, Valuation.map_neg, Valuation.map_inv, hq]
    have h0 : z ≠ 0 := by rintro rfl; simp at hz1
    exact ((Valuation.one_lt_val_iff _ h0).1 hz1).trans_eq' (Valuation.map_inv _ _)
  · have hzB := hzT B (Finset.mem_erase.2 ⟨hB1, hB⟩)
    rw [map_mul, Valuation.map_inv, Valuation.map_one_add_of_lt _ hzB, inv_one, mul_one]
    exact hzB

end G
end PadicSections
