import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.BasisIntegrality

noncomputable section

namespace PadicSections
namespace V

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ} {d : Fin (m + 1) → ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}
  (V : ValuationSubring F)

theorem valuation_tableBasis_pow_le (hK : ∀ a : K, algebraMap K F a ∈ V) (hd : MulTableDegreeCondition m d c)
    (hr : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∉ V) (i : Fin (m + 1)) :
    V.valuation (om i) ^ (m + 1) ≤ V.valuation x ^ d i := by
  have hs : 1 < V.valuation x := lt_of_not_ge fun h => hx ((V.valuation_le_one_iff _).1 h)
  have hs0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  let ρ : Fin (m + 1) → V.ValueGroup := fun i => V.valuation (om i) ^ (m + 1) / V.valuation x ^ d i
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ ρ Finset.univ_nonempty
  have hρ : ∀ k, V.valuation (om k) ^ (m + 1) ≤ ρ i0 * V.valuation x ^ d k := fun k => by
    have := hmax k (Finset.mem_univ _)
    rwa [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0))] at this
  have hμ1 : 1 ≤ ρ i0 := by
    have := hmax 0 (Finset.mem_univ _)
    simp only [ρ, hr.1, map_one, one_pow, hd.1, pow_zero, div_one] at this
    exact this
  have hbound : ∀ j, (V.valuation (om j) ^ (m + 1)) ^ 2 ≤ ρ i0 * (V.valuation x ^ d j) ^ 2 := by
    intro j
    rw [← pow_mul, mul_comm (m + 1) 2, pow_mul, pow_two (V.valuation (om j)), ← map_mul, hr.2 j j]
    refine v_sum_pow_le V _ (m + 1) _ fun k => ?_
    by_cases hc : c j j k = 0
    · simp [hc]
    · rw [map_mul, mul_pow, v_poly_eq V hK x hs hc]
      have hdk := hd.2.2.1 j j k hc
      calc (V.valuation x ^ (c j j k).natDegree) ^ (m + 1) * V.valuation (om k) ^ (m + 1)
          ≤ (V.valuation x ^ (c j j k).natDegree) ^ (m + 1) * (ρ i0 * V.valuation x ^ d k) :=
            mul_le_mul' le_rfl (hρ k)
        _ = ρ i0 * V.valuation x ^ ((m + 1) * (c j j k).natDegree + d k) := by
            rw [← pow_mul, mul_left_comm, ← pow_add, mul_comm (c j j k).natDegree (m + 1)]
        _ ≤ ρ i0 * V.valuation x ^ (2 * d j) :=
            mul_le_mul' le_rfl (pow_le_pow_right₀ hs.le (by linarith))
        _ = ρ i0 * (V.valuation x ^ d j) ^ 2 := by rw [← pow_mul, mul_comm (d j) 2]
  have hsq : ρ i0 ^ 2 ≤ ρ i0 := by
    have := hbound i0
    show (V.valuation (om i0) ^ (m + 1) / V.valuation x ^ d i0) ^ 2 ≤ _
    rw [div_pow, div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ (pow_ne_zero _ hs0)))]
    exact this
  have hμ := le_one_of_one_le_of_sq_le_self hμ1 hsq
  calc V.valuation (om i) ^ (m + 1) ≤ ρ i0 * V.valuation x ^ d i := hρ i
    _ ≤ 1 * V.valuation x ^ d i := mul_le_mul' hμ le_rfl
    _ = V.valuation x ^ d i := one_mul _


theorem valuation_tableBasis_pow_eq (hK : ∀ a : K, algebraMap K F a ∈ V) (hd : MulTableDegreeCondition m d c)
    (hr : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∉ V) (i : Fin (m + 1)) :
    V.valuation (om i) ^ (m + 1) = V.valuation x ^ d i := by
  have hs : 1 < V.valuation x := lt_of_not_ge fun h => hx ((V.valuation_le_one_iff _).1 h)
  have hs0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have hup := valuation_tableBasis_pow_le V hK hd hr hx
  have hij : i + -i = 0 := add_neg_cancel i
  obtain ⟨hu, hdeg⟩ := hd.2.2.2 i (-i)
  rw [hij] at hu hdeg
  have hc0 : c i (-i) 0 ≠ 0 := fun h => by
    rw [h, Polynomial.leadingCoeff_zero] at hu; exact not_isUnit_zero hu
  have hterm0 : V.valuation ((c i (-i) 0).eval₂ (algebraMap K F) x * om 0) ^ (m + 1) =
      V.valuation x ^ (d i + d (-i)) := by
    rw [hr.1, mul_one, v_poly_eq V hK x hs hc0, ← pow_mul, ← hdeg, hd.1, add_zero,
      mul_comm]
  have hlt : ∀ k, k ≠ 0 → V.valuation ((c i (-i) k).eval₂ (algebraMap K F) x * om k) ^ (m + 1) <
      V.valuation x ^ (d i + d (-i)) := by
    intro k hk
    by_cases hc : c i (-i) k = 0
    · simp only [hc, Polynomial.eval₂_zero, zero_mul, map_zero]
      rw [zero_pow (by omega)]
      exact pow_pos (lt_trans zero_lt_one hs) _
    · have hne : (m + 1) * (c i (-i) k).natDegree + d k ≠ d i + d (-i) := by
        intro heq
        have h1 : (d k + (m + 1) * (c i (-i) k).natDegree) % (m + 1) = (d i + d (-i)) % (m + 1) := by
          rw [add_comm, heq]
        rw [Nat.add_mul_mod_self_left, hd.2.1 k, Nat.add_mod, hd.2.1 i, hd.2.1 (-i),
          ← Fin.val_add, hij] at h1
        exact hk (Fin.ext h1)
      rw [map_mul, mul_pow, v_poly_eq V hK x hs hc]
      calc (V.valuation x ^ (c i (-i) k).natDegree) ^ (m + 1) * V.valuation (om k) ^ (m + 1)
          ≤ (V.valuation x ^ (c i (-i) k).natDegree) ^ (m + 1) * V.valuation x ^ d k :=
            mul_le_mul' le_rfl (hup k)
        _ = V.valuation x ^ ((m + 1) * (c i (-i) k).natDegree + d k) := by
            rw [← pow_mul, ← pow_add, mul_comm (c i (-i) k).natDegree (m + 1)]
        _ < V.valuation x ^ (d i + d (-i)) :=
            pow_lt_pow_right₀ hs (lt_of_le_of_ne (hd.2.2.1 i (-i) k hc) hne)
  have hne0 : V.valuation ((c i (-i) 0).eval₂ (algebraMap K F) x * om 0) ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hterm0
    exact pow_ne_zero _ hs0 hterm0.symm
  have hprod : V.valuation (om i * om (-i)) =
      V.valuation ((c i (-i) 0).eval₂ (algebraMap K F) x * om 0) := by
    rw [hr.2 i (-i)]
    classical
    refine v_sum_eq V Finset.univ _ (Finset.mem_univ 0) hne0 fun k _ hk => ?_
    exact lt_of_pow_lt_pow_left₀ (m + 1) zero_le (by rw [hterm0]; exact hlt k hk)
  have hmul : V.valuation (om i) ^ (m + 1) * V.valuation (om (-i)) ^ (m + 1) =
      V.valuation x ^ d i * V.valuation x ^ d (-i) := by
    rw [← mul_pow, ← map_mul, hprod, hterm0, pow_add]
  exact eq_of_le_of_le_of_mul_eq_mul (hup i) (hup (-i)) hmul (pow_ne_zero _ hs0)

end

end V
end PadicSections
