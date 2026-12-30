import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

noncomputable section

namespace PadicSections
namespace G

open HE

section
variable {K : Type} [Field K]

theorem closure_pow_pow_mul_eq_self {p : ℕ} {x : Cl K} {n : ℕ} (h : x ^ (p ^ n) = x) :
    ∀ m : ℕ, x ^ (p ^ (n * m)) = x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem kSet_eq_coe_constants (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] :
    (kSet (K := K) p : Set (Cl K)) = constSet ka (Cl K) := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hf]
  have hf1 : 1 ≤ (f : ℕ) := f.pos
  ext x
  simp only [kSet, constSet, hq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [← pow_mul, mul_comm]
    exact closure_pow_pow_mul_eq_self hx _
  · rintro ⟨n, hn, hx⟩
    refine ⟨(f : ℕ) * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [pow_mul]; exact hx

end

end G
end PadicSections

end
