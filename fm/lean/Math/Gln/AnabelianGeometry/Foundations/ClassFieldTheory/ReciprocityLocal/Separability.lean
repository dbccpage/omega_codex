import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Values
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem mem_constants_of_mem_closureConstantField {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {z : Cl K}
    (hz : z ∈ ClosureConstantField (K := K) p) : z ∈ kSet (K := K) p := by
  have := Fact.mk hp
  letI := ZMod.algebra (Cl K) p
  rw [closureConstantField_eq_algebraicClosure hp] at hz
  exact (mem_kSet_iff_isAlgebraic hp z).2 (mem_algebraicClosure_iff.1 hz)

theorem valuation_eq_one_of_mem_closureConstantField₂ {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (w : ValuationSubring (Cl K))
    {z : Cl K} (hz : z ∈ ClosureConstantField (K := K) p) (hz0 : z ≠ 0) : w.valuation z = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ w hz0]
  obtain ⟨n, hn, h⟩ := mem_constants_of_mem_closureConstantField hp hz
  obtain ⟨m, hm, h'⟩ := mem_constants_of_mem_closureConstantField hp (Subfield.inv_mem _ hz)
  exact ⟨mem_valuationSubring_of_pow_prime_pow_eq_self hp w hn h, mem_valuationSubring_of_pow_prime_pow_eq_self hp w hm h'⟩

theorem closureConstant_eq_of_congr_valuation {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (w : ValuationSubring (Cl K))
    {c₁ c₂ : Cl K} (h₁ : c₁ ∈ ClosureConstantField (K := K) p) (h₂ : c₂ ∈ ClosureConstantField (K := K) p)
    (h : w.valuation (c₁ - c₂) < 1) : c₁ = c₂ := by
  by_contra hne
  have := valuation_eq_one_of_mem_closureConstantField₂ hp w (Subfield.sub_mem _ h₁ h₂) (sub_ne_zero.2 hne)
  rw [this] at h
  exact lt_irrefl _ h

theorem eq_one_of_pow_char_pow_eq_one_for_frobenius {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {z : Cl K} (k : ℕ)
    (h : z ^ (p ^ k) = 1) : z = 1 := by
  have := Fact.mk hp
  have h2 : (z - 1) ^ (p ^ k) = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)).1 h2)

end FunctionFieldLFunctionRoots
end G
end PadicSections
