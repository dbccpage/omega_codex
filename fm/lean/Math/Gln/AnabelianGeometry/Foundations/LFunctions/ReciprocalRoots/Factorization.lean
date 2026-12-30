import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RootProductExistence

open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem exists_prod (r : ℕ) : ∀ (L : K[X]), L.natDegree ≤ r → L.coeff 0 = 1 →
    ∃ α : Fin r → K, L = ∏ i, (1 - C (α i) * X) := by
  induction r with
  | zero =>
    intro L hd h0
    refine ⟨Fin.elim0, ?_⟩
    rw [eq_C_of_natDegree_le_zero hd, h0]
    simp
  | succ r ih =>
    intro L hd h0
    by_cases hL : L.natDegree = 0
    · refine ⟨fun _ => 0, ?_⟩
      rw [eq_C_of_natDegree_eq_zero hL, h0]
      simp
    · have hdeg : 0 < L.degree := natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root L (ne_of_gt hdeg)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [IsRoot, ← coeff_zero_eq_eval_zero, h0] at hx
        exact one_ne_zero hx
      have hLQ : (X - C x) * (L /ₘ (X - C x)) = L := mul_divByMonic_eq_iff_isRoot.mpr hx
      have hlin : (1 - C x⁻¹ * X) * C (-x) = X - C x := by
        have hx' : (-x) * x⁻¹ = -1 := by field_simp
        calc (1 - C x⁻¹ * X) * C (-x) = C (-x) - C ((-x) * x⁻¹) * X := by rw [C_mul]; ring
          _ = X - C x := by rw [hx', map_neg, map_neg, C_1]; ring
      have hfac : L = (1 - C x⁻¹ * X) * (C (-x) * (L /ₘ (X - C x))) := by
        rw [← mul_assoc, hlin, hLQ]
      have hM0 : (C (-x) * (L /ₘ (X - C x))).coeff 0 = 1 := by
        have h := h0
        rw [hfac, mul_coeff_zero] at h
        simpa using h
      have hMd : (C (-x) * (L /ₘ (X - C x))).natDegree ≤ r := by
        rw [natDegree_C_mul (neg_ne_zero.mpr hx0), natDegree_divByMonic _ (monic_X_sub_C x),
          natDegree_X_sub_C]
        omega
      obtain ⟨β, hβ⟩ := ih _ hMd hM0
      refine ⟨Fin.cons x⁻¹ β, ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      conv_lhs => rw [hfac, hβ]

end RootProductExistence
end G
end PadicSections
