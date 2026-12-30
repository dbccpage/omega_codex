import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.UnitFactorization

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem natDegree_lt_of_eq_X_sub_C_mul {A A1 : K[X]} {a : K} (h : A = (X - C a) * A1) (hA : A ≠ 0) :
    A1.natDegree < A.natDegree := by
  have hA1 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact hA h
  rw [h, natDegree_mul (X_sub_C_ne_zero a) hA1, natDegree_X_sub_C]; omega

theorem natDegree_le_of_eq_X_sub_C_mul {A A1 : K[X]} {a : K} (h : A = (X - C a) * A1) :
    A1.natDegree ≤ A.natDegree := by
  by_cases hA : A = 0
  · have : A1 = 0 := by
      rw [hA] at h; exact (mul_eq_zero.1 h.symm).resolve_left (X_sub_C_ne_zero a)
    simp [this]
  · exact (natDegree_lt_of_eq_X_sub_C_mul h hA).le

theorem factorsAsPowMulUnitAtPoint_aeval_add_mul {X0 Y0 : F} {a b : K} {t : F} (ht : t ≠ 0)
    (hx : FactorsAsPowMulUnitAtPoint X0 Y0 a b t (X0 - algebraMap K F a))
    (step : ∀ A B : K[X], ¬ (A.eval a = 0 ∧ B.eval a = 0) → aeval X0 A + aeval X0 B * Y0 ≠ 0 →
      FactorsAsPowMulUnitAtPoint X0 Y0 a b t (aeval X0 A + aeval X0 B * Y0)) :
    ∀ A B : K[X], aeval X0 A + aeval X0 B * Y0 ≠ 0 →
      FactorsAsPowMulUnitAtPoint X0 Y0 a b t (aeval X0 A + aeval X0 B * Y0) := by
  suffices H : ∀ n : ℕ, ∀ A B : K[X], A.natDegree + B.natDegree ≤ n →
      aeval X0 A + aeval X0 B * Y0 ≠ 0 → FactorsAsPowMulUnitAtPoint X0 Y0 a b t (aeval X0 A + aeval X0 B * Y0) from
    fun A B hr => H _ A B le_rfl hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hn hr
    by_cases hab : A.eval a = 0 ∧ B.eval a = 0
    · obtain ⟨A1, hA1⟩ := dvd_iff_isRoot.2 hab.1
      obtain ⟨B1, hB1⟩ := dvd_iff_isRoot.2 hab.2
      have e : aeval X0 A + aeval X0 B * Y0 =
          (X0 - algebraMap K F a) * (aeval X0 A1 + aeval X0 B1 * Y0) := by
        rw [hA1, hB1]; simp only [map_mul, map_sub, aeval_X, aeval_C]; ring
      have hr1 : aeval X0 A1 + aeval X0 B1 * Y0 ≠ 0 := by
        intro h0; apply hr; rw [e, h0, mul_zero]
      have hlt : A1.natDegree + B1.natDegree < n := by
        have hAB : A ≠ 0 ∨ B ≠ 0 := by
          by_contra hc; push Not at hc; apply hr; simp [hc.1, hc.2]
        rcases hAB with hA | hB
        · have := natDegree_lt_of_eq_X_sub_C_mul hA1 hA; have := natDegree_le_of_eq_X_sub_C_mul hB1; omega
        · have := natDegree_le_of_eq_X_sub_C_mul hA1; have := natDegree_lt_of_eq_X_sub_C_mul hB1 hB; omega
      rw [e]; exact factorsAsPowMulUnitAtPoint_mul ht hx (ih _ hlt A1 B1 le_rfl hr1)
    · exact step A B hab hr

theorem factorsAsPowMulUnit_of_ne_zero {X0 Y0 : F} {P : K[X]} {a b : K} {t : F} (ht : t ≠ 0)
    (heq : Y0 ^ 2 = aeval X0 P) (hgen : IntermediateField.adjoin K ({X0, Y0} : Set F) = ⊤)
    (hr : ∀ A B : K[X], aeval X0 A + aeval X0 B * Y0 ≠ 0 →
      FactorsAsPowMulUnitAtPoint X0 Y0 a b t (aeval X0 A + aeval X0 B * Y0)) (h : F) (hh : h ≠ 0) :
    FactorsAsPowMulUnitAtPoint X0 Y0 a b t h := by
  have hm : h ∈ IntermediateField.adjoin K ({X0, Y0} : Set F) := by rw [hgen]; trivial
  obtain ⟨r, hr', s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hm
  obtain ⟨A, B, rfl⟩ := exists_eq_aeval_add_aeval_mul_of_mem_adjoin heq hr'
  obtain ⟨A', B', rfl⟩ := exists_eq_aeval_add_aeval_mul_of_mem_adjoin heq hs
  have hs0 : aeval X0 A' + aeval X0 B' * Y0 ≠ 0 := by intro h0; apply hh; rw [h0, div_zero]
  have hr0 : aeval X0 A + aeval X0 B * Y0 ≠ 0 := by intro h0; apply hh; rw [h0, zero_div]
  rw [div_eq_mul_inv]; exact factorsAsPowMulUnitAtPoint_mul ht (hr _ _ hr0) (factorsAsPowMulUnitAtPoint_inv (hr _ _ hs0))
