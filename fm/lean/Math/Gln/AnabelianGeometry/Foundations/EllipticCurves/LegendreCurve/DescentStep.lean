import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.FinitelyManyZeros
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreSpecialization

variable {K : Type} [Field K]

theorem sq_of_mul [IsAlgClosed K] {P Q R : K[X]} (h : IsCoprime P Q) (e : P * Q = R ^ 2) : ∃ S, P = S ^ 2 := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' h e
  obtain ⟨u, hu⟩ := hd
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq r (n := 2) (by norm_num)
  refine ⟨d * C z, ?_⟩
  rw [← hu, ← hru, ← hz, map_pow]; ring

theorem cop_comb {A B : K[X]} (h : IsCoprime A B) (l1 m1 l2 m2 : K) (hd : l1 * m2 - l2 * m1 ≠ 0) :
    IsCoprime (C l1 * A + C m1 * B) (C l2 * A + C m2 * B) := by
  obtain ⟨u, v, huv⟩ := h
  have hD : C (l1 * m2 - l2 * m1)⁻¹ * (C l1 * C m2 - C l2 * C m1) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, inv_mul_cancel₀ hd, map_one]
  refine ⟨C (l1 * m2 - l2 * m1)⁻¹ * (u * C m2 - v * C l2), C (l1 * m2 - l2 * m1)⁻¹ * (v * C l1 - u * C m1), ?_⟩
  linear_combination (C (l1 * m2 - l2 * m1)⁻¹ * (C l1 * C m2 - C l2 * C m1)) * huv + hD

theorem deg_comb (A B : K[X]) (l m : K) : (C l * A + C m * B).natDegree ≤ max A.natDegree B.natDegree := by
  refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
  · exact natDegree_C_mul_le _ _
  · exact natDegree_C_mul_le _ _

theorem pw (l m : Fin 4 → K) (h01 : l 0 * m 1 - l 1 * m 0 ≠ 0) (h02 : l 0 * m 2 - l 2 * m 0 ≠ 0)
    (h03 : l 0 * m 3 - l 3 * m 0 ≠ 0) (h12 : l 1 * m 2 - l 2 * m 1 ≠ 0) (h13 : l 1 * m 3 - l 3 * m 1 ≠ 0)
    (h23 : l 2 * m 3 - l 3 * m 2 ≠ 0) : ∀ i j, i ≠ j → l i * m j - l j * m i ≠ 0 := by
  intro i j hij
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 1, 1 => exact absurd rfl hij
  | 2, 2 => exact absurd rfl hij
  | 3, 3 => exact absurd rfl hij
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 0, 3 => exact h03
  | 1, 2 => exact h12
  | 1, 3 => exact h13
  | 2, 3 => exact h23
  | 1, 0 => exact fun e => h01 (by linear_combination -e)
  | 2, 0 => exact fun e => h02 (by linear_combination -e)
  | 3, 0 => exact fun e => h03 (by linear_combination -e)
  | 2, 1 => exact fun e => h12 (by linear_combination -e)
  | 3, 1 => exact fun e => h13 (by linear_combination -e)
  | 3, 2 => exact fun e => h23 (by linear_combination -e)

theorem step [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {A B U W : K[X]} (hUW : IsCoprime U W) (l m : Fin 4 → K)
    (D : K) (hD : D = l 0 * m 1 - l 1 * m 0) (hD0 : D ≠ 0)
    (hU : C (l 0) * A + C (m 0) * B = U ^ 2) (hW : C (l 1) * A + C (m 1) * B = W ^ 2) (i : Fin 4)
    (hi0 : l 0 * m i - l i * m 0 ≠ 0) (hi1 : l i * m 1 - l 1 * m i ≠ 0)
    (hsq : ∃ S, C (l i) * A + C (m i) * B = S ^ 2) :
    ∃ s r : K, s ≠ 0 ∧ r ≠ 0 ∧ s ^ 2 * D = l i * m 1 - l 1 * m i ∧ r ^ 2 * D = l i * m 0 - l 0 * m i ∧
      (∃ G, C s * U + C r * W = G ^ 2) ∧ ∃ H, C s * U + C (-r) * W = H ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((l i * m 1 - l 1 * m i) / D) (n := 2) (by norm_num)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((l i * m 0 - l 0 * m i) / D) (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hi1; rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hs
    exact hs.resolve_right hD0
  have hr0 : r ≠ 0 := by
    rintro rfl; apply hi0; rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hr
    linear_combination -(hr.resolve_right hD0)
  have es : s ^ 2 * D = l i * m 1 - l 1 * m i := by rw [hs]; field_simp
  have er : r ^ 2 * D = l i * m 0 - l 0 * m i := by rw [hr]; field_simp
  refine ⟨s, r, hs0, hr0, es, er, ?_⟩
  have e1 : s ^ 2 * l 0 - r ^ 2 * l 1 = l i := by
    apply mul_right_cancel₀ hD0; linear_combination l 0 * es - l 1 * er - l i * hD
  have e2 : s ^ 2 * m 0 - r ^ 2 * m 1 = m i := by
    apply mul_right_cancel₀ hD0; linear_combination m 0 * es - m 1 * er - m i * hD
  have ce1 : C (l i) = C s ^ 2 * C (l 0) - C r ^ 2 * C (l 1) := by
    rw [← e1]; simp only [map_sub, map_mul, map_pow]
  have ce2 : C (m i) = C s ^ 2 * C (m 0) - C r ^ 2 * C (m 1) := by
    rw [← e2]; simp only [map_sub, map_mul, map_pow]
  have fac : C (l i) * A + C (m i) * B = (C s * U + C r * W) * (C s * U + C (-r) * W) := by
    rw [map_neg]; linear_combination A * ce1 + B * ce2 + C s ^ 2 * hU - C r ^ 2 * hW
  have hc : IsCoprime (C s * U + C r * W) (C s * U + C (-r) * W) :=
    cop_comb hUW s r s (-r) (by
      intro h; have : 2 * (s * r) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · exact h2 h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact hs0 h''
        · exact hr0 h'')
  obtain ⟨S, hS⟩ := hsq
  rw [fac] at hS
  exact ⟨sq_of_mul hc hS, sq_of_mul hc.symm (by rw [mul_comm]; exact hS)⟩

end PadicSections.G.LegendreSpecialization
