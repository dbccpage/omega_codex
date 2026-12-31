import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_place_of_mem_LSp_single_of_ne (a₀ : B.HPlace ka K) (s : ℤ) (pi : B.HPlace ka K → K)
    (hpi : ∀ V, B.IsUnif V (pi V)) (f : K) (hf : f ∈ B.LSp (Finsupp.single a₀ s)) (W : B.HPlace ka K)
    (hW : W ≠ a₀) : f ∈ W.1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    have := hx W (pi W) (hpi W)
    rw [Finsupp.single_apply, if_neg (Ne.symm hW), neg_zero, zpow_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this
  | zero => exact W.1.zero_mem
  | add x y _ _ hx hy => exact W.1.add_mem _ _ hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def]; exact W.1.mul_mem _ _ (W.2.1 c) hx

theorem valuation_le_of_mem_LSp_single (a₀ : B.HPlace ka K) (s : ℤ) (t : K) (ht : B.IsUnif a₀ t) (f : K)
    (hf : f ∈ B.LSp (Finsupp.single a₀ s)) : a₀.1.valuation f ≤ a₀.1.valuation t ^ (-s) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    have := hx a₀ t ht
    rwa [Finsupp.single_eq_same] at this
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have : a₀.1.valuation (algebraMap ka K c) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (a₀.2.1 c)
    calc a₀.1.valuation (algebraMap ka K c) * a₀.1.valuation x ≤ 1 * a₀.1.valuation x := by gcongr
      _ = _ := one_mul _
      _ ≤ _ := hx

theorem pow_mul_pow_mem_of_mem_LSp_single (a₀ : B.HPlace ka K) (s μ : ℕ) (t y f : K) (ht : B.IsUnif a₀ t)
    (hy : a₀.1.valuation y ≤ a₀.1.valuation t ^ (μ : ℤ))
    (hf : f ∈ B.LSp (Finsupp.single a₀ (s : ℤ))) : y ^ s * f ^ μ ∈ a₀.1 := by
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow, map_pow]
  have h1 := valuation_le_of_mem_LSp_single a₀ s t ht f hf
  rw [zpow_neg, zpow_natCast] at h1
  rw [zpow_natCast] at hy
  set x := a₀.1.valuation t
  calc a₀.1.valuation y ^ s * a₀.1.valuation f ^ μ ≤ (x ^ μ) ^ s * ((x ^ s)⁻¹) ^ μ := by gcongr
    _ = x ^ (μ * s) * (x ^ (μ * s))⁻¹ := by rw [← pow_mul, inv_pow, ← pow_mul, mul_comm s μ]
    _ ≤ 1 := by
      rcases eq_or_ne (x ^ (μ * s)) 0 with h | h
      · rw [h, zero_mul]; exact zero_le
      · rw [mul_inv_cancel₀ h]

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
