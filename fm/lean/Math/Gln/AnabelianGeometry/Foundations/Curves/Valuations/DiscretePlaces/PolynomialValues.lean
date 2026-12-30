import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.Statements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL]

theorem place_valuation_algebraMap_eq_one₂₃ (P : HPlace L FL) {a : L} (ha : a ≠ 0) :
    P.1.valuation (algebraMap L FL a) = 1 := by
  have h1 : P.1.valuation (algebraMap L FL a) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 a)
  have h2 : P.1.valuation (algebraMap L FL a⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 _)
  have h3 : P.1.valuation (algebraMap L FL a) * P.1.valuation (algebraMap L FL a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  by_contra hne
  have hlt := lt_of_le_of_ne h1 hne
  have : P.1.valuation (algebraMap L FL a) * P.1.valuation (algebraMap L FL a⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem aeval_mem_place_of_mem₅ (P : HPlace L FL) {t : FL} (ht : t ∈ P.1) (p : Polynomial L) :
    Polynomial.aeval t p ∈ P.1 := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C]; exact P.2.1 a
  | add p q hp hq => rw [map_add]; exact P.1.add_mem _ _ hp hq
  | monomial n a hp =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact P.1.mul_mem _ _ hp ht

theorem exists_valuation_aeval_eq_pow₄ (P : HPlace L FL) {t : FL} (ht1 : P.1.valuation t < 1) :
    ∀ (N : ℕ) (p : Polynomial L), p.natDegree ≤ N → p ≠ 0 →
      ∃ k : ℕ, P.1.valuation (Polynomial.aeval t p) = P.1.valuation t ^ k := by
  have htP : t ∈ P.1 := (P.1.valuation_le_one_iff _).1 ht1.le
  intro N
  induction N with
  | zero =>
    intro p hp hp0
    rw [Polynomial.eq_C_of_natDegree_le_zero hp] at hp0 ⊢
    refine ⟨0, ?_⟩
    rw [Polynomial.aeval_C, pow_zero]
    exact place_valuation_algebraMap_eq_one₂₃ P (fun h => hp0 (by rw [h, Polynomial.C_0]))
  | succ N ih =>
    intro p hp hp0
    have hsplit := Polynomial.X_mul_divX_add p
    by_cases h0 : p.coeff 0 = 0
    · have hp' : p = Polynomial.X * p.divX := by
        rw [h0, Polynomial.C_0, add_zero] at hsplit
        exact hsplit.symm
      have hd0 : p.divX ≠ 0 := fun h => hp0 (by rw [hp', h, mul_zero])
      have hdN : p.divX.natDegree ≤ N := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      obtain ⟨k, hk⟩ := ih p.divX hdN hd0
      refine ⟨k + 1, ?_⟩
      rw [hp', map_mul, Polynomial.aeval_X, map_mul, hk, pow_succ']
    · refine ⟨0, ?_⟩
      rw [pow_zero, ← hsplit, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X]
      have hc : P.1.valuation (algebraMap L FL (p.coeff 0)) = 1 := place_valuation_algebraMap_eq_one₂₃ P h0
      have hlt : P.1.valuation (t * Polynomial.aeval t p.divX) <
          P.1.valuation (algebraMap L FL (p.coeff 0)) := by
        rw [hc, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          ((P.1.valuation_le_one_iff _).2 (aeval_mem_place_of_mem₅ P htP _))) ht1
      rw [add_comm, Valuation.map_add_eq_of_lt_left _ hlt, hc]

end V
end PadicSections
