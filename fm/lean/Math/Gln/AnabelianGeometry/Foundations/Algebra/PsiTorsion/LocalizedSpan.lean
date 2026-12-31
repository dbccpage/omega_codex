import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.ClearingDenominators

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace LocalizedSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

theorem R0_neg {a : X.A} (ha : a ∈ R0 X La) : -a ∈ R0 X La := neg_mem ha

def LocalizedAwaySubring (hC : IsIntegralLiftChoice X La S) : Subring X.A where
  carrier := {a | ∃ i : ℕ, S ^ i * a ∈ R0 X La}
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem' hC hi hj⟩
  one_mem' := ⟨0, by rw [pow_zero, mul_one]; exact one_mem hC⟩
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    have e : S ^ (i + j) * (a + b) = S ^ j * (S ^ i * a) + S ^ i * (S ^ j * b) := by ring
    rw [e]
    exact add_mem (mul_mem' hC (pow_mem' hC (S_mem hC) _) hi)
      (mul_mem' hC (pow_mem' hC (S_mem hC) _) hj)
  zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [mul_neg]; exact neg_mem hi⟩

variable (hC : IsIntegralLiftChoice X La S)
include hC

theorem mem_localizedSpan_iff {a : X.A} : a ∈ LocalizedAwaySubring hC ↔ ∃ i : ℕ, S ^ i * a ∈ R0 X La := Iff.rfl

theorem R0_le {a : X.A} (ha : a ∈ R0 X La) : a ∈ LocalizedAwaySubring hC := ⟨0, by rwa [pow_zero, one_mul]⟩

theorem S_inv_mem {v : X.A} (hv : S * v = 1) : v ∈ LocalizedAwaySubring hC :=
  ⟨1, by rw [pow_one, hv]; exact one_mem hC⟩

theorem y_inv_mem {v : X.A} (hv : X.Dt.y * v = 1) : v ∈ LocalizedAwaySubring hC := by
  obtain ⟨-, -, -, -, -, -, ⟨m, z, hz, hm⟩, -⟩ := hC
  exact ⟨m, by rw [hm, mul_comm X.Dt.y, mul_assoc, hv, mul_one]; exact hz⟩

theorem H_mem (i : Fin X.t) : X.H i ∈ LocalizedAwaySubring hC := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hC
  obtain ⟨m, hm, -⟩ := h i; exact ⟨m, hm⟩

theorem units_inv_pow_mem_localizedSpan (i : Fin X.t) :
    (((X.h i)⁻¹ : X.Aˣ) : X.A) ^ (X.q ^ (X.κ - 1)) ∈ LocalizedAwaySubring hC := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hC
  obtain ⟨m, -, hm⟩ := h i; exact ⟨m, hm⟩

theorem aeval_R0 (P : Polynomial X.Wk) : aeval X.Dt.y P ∈ R0 X La := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (pow_mem' hC (y_mem hC) n)

theorem aeval_mem (P : Polynomial X.Wk) : aeval X.Dt.y P ∈ LocalizedAwaySubring hC := R0_le hC (aeval_R0 hC P)

theorem Dy_mem_RR (P : Polynomial X.Wk) : X.EvalAtCoordinate P ∈ LocalizedAwaySubring hC := by
  rw [Dy_eq_aeval]; exact aeval_mem hC P

theorem E_mem (a : X.A) : ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ LocalizedAwaySubring hC := by
  obtain ⟨m, hm⟩ := ThetaImageClearingDenominators.exists_pow_mul_mem_of_clearing_denominators hC a; exact ⟨m, R0_le hC hm⟩

theorem D0_mem (hX : X.IsFrobeniusLevelData) (a : X.A) : ∃ m : ℕ, X.EvalAtCoordinate X.D0 ^ m * a ∈ LocalizedAwaySubring hC := by
  obtain ⟨m, hm⟩ := E_mem hC a
  obtain ⟨v, hv⟩ := (PsiIterateDenominator.y_unit hX).exists_right_inv
  refine ⟨m, ?_⟩
  have e : X.EvalAtCoordinate X.D0 ^ m * a = v ^ m * ((X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a) := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_comm v, hv, one_pow, one_mul]
  rw [e]; exact (LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).pow_mem (y_inv_mem hC hv) m) hm

end LocalizedSubring
end Hzk
end G
end PadicSections
