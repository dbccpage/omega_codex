import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.ConstantGrowthStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeOnConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial IntermediateField

theorem pow_pow_eq_self_of_pow_eq_self₁₀ {F : Type} [Field F] {x : F} {N : ℕ} (h : x ^ N = x) (k : ℕ) :
    x ^ (N ^ k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

theorem pow_card_mem_constSet {ka Om : Type} [Finite ka] [Field Om] {c : Om} (hc : c ∈ constSet ka Om) :
    c ^ Nat.card ka ∈ constSet ka Om := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem frobenius_pow_apply_constSet {ka K : Type} [Finite ka] [Field K] (φ : HE.GK K)
    (hφ : ∀ c : HE.Cl K, c ∈ constSet ka (HE.Cl K) → φ c = c ^ Nat.card ka) (j : ℕ) :
    ∀ c : HE.Cl K, c ∈ constSet ka (HE.Cl K) → (φ ^ j) c = c ^ (Nat.card ka ^ j) := by
  induction j with
  | zero => intro c _; simp
  | succ j ih =>
    intro c hc
    rw [pow_succ, AlgEquiv.mul_apply, hφ c hc, ih _ (pow_card_mem_constSet hc), ← pow_mul, pow_succ,
      mul_comm]

end FunctionFieldLFunctionRoots
end G
end PadicSections
