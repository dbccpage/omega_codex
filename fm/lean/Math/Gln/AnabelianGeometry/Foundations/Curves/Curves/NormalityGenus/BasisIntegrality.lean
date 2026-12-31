import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.PolynomialValues

noncomputable section

namespace PadicSections
namespace V

theorem eq_of_le_of_le_of_mul_eq_mul {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b A B : Γ}
    (ha : a ≤ A) (hb : b ≤ B) (h : a * b = A * B) (hB : B ≠ 0) : a = A := by
  by_contra hne
  have h1 : a * b ≤ a * B := mul_le_mul' le_rfl hb
  have h2 : a * B < A * B := mul_lt_mul_of_pos_right (lt_of_le_of_ne ha hne) (zero_lt_iff.2 hB)
  exact lt_irrefl _ (h ▸ lt_of_le_of_lt h1 h2)

theorem le_one_of_one_le_of_sq_le_self {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {μ : Γ}
    (h1 : 1 ≤ μ) (h : μ ^ 2 ≤ μ) : μ ≤ 1 := by
  have hμ : μ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h1)
  have := mul_le_mul' h (le_refl μ⁻¹)
  rwa [pow_two, mul_assoc, mul_inv_cancel₀ hμ, mul_one] at this

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ} {d : Fin (m + 1) → ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}
  (V : ValuationSubring F)

theorem poly_memV (hK : ∀ a : K, algebraMap K F a ∈ V) (hx : x ∈ V) (p : Polynomial K) :
    p.eval₂ (algebraMap K F) x ∈ V := by
  rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range]
  refine sum_mem fun n _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _) (pow_mem hx n)

theorem tableBasis_mem_valuationSubring (hK : ∀ a : K, algebraMap K F a ∈ V)
    (hr : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∈ V) (i : Fin (m + 1)) : om i ∈ V := by
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (om i))
    Finset.univ_nonempty
  have hμ1 : 1 ≤ V.valuation (om i0) := by
    have := hmax 0 (Finset.mem_univ _)
    rwa [hr.1, map_one] at this
  have hsq : V.valuation (om i0) ^ 2 ≤ V.valuation (om i0) := by
    rw [pow_two, ← map_mul, hr.2 i0 i0]
    obtain ⟨k, -, hk⟩ := v_sum_le_exists V Finset.univ Finset.univ_nonempty
      (fun k => (c i0 i0 k).eval₂ (algebraMap K F) x * om k)
    refine le_trans hk ?_
    rw [map_mul]
    calc V.valuation ((c i0 i0 k).eval₂ (algebraMap K F) x) * V.valuation (om k)
        ≤ 1 * V.valuation (om i0) :=
          mul_le_mul' ((V.valuation_le_one_iff _).2 (poly_memV V hK hx _))
            (hmax k (Finset.mem_univ _))
      _ = V.valuation (om i0) := one_mul _
  have hμ := le_one_of_one_le_of_sq_le_self hμ1 hsq
  exact (V.valuation_le_one_iff _).1 (le_trans (hmax i (Finset.mem_univ _)) hμ)

theorem mem_valuationSubring_of_mem_adjoin_of_mulTable (hK : ∀ a : K, algebraMap K F a ∈ V)
    (hr : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∈ V) :
    ∀ y ∈ Algebra.adjoin K (insert x (Set.range om)), y ∈ V := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with h | ⟨i, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact hx
    · exact tableBasis_mem_valuationSubring V hK hr hx i
  | algebraMap a => exact hK a
  | add y z _ _ h1 h2 => exact add_mem h1 h2
  | mul y z _ _ h1 h2 => exact mul_mem h1 h2

end

end V
end PadicSections
