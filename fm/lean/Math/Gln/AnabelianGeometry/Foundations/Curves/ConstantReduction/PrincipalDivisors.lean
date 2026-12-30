import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfSections

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem reduction_mem_principal {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (huF : ∀ V : B.HPlace κ F, ∃ t : F, B.IsUnif V t)
    (hdF : ∀ a : F, a ≠ 0 → ∃ D : B.HDiv κ F, B.IsDivOf κ F a D)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    {D : B.HDiv κ F} (hD : D ∈ B.Prin κ F) :
    (Finsupp.mapDomain rp D : B.HDiv k L) ∈ B.Prin k L := by
  obtain ⟨f, hf0, hfD⟩ := hD
  obtain ⟨-, -, -, h4, -, h6, -⟩ := hRd
  obtain ⟨a, ha⟩ := h4 f
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at ha
    exact hf0 ha
  have hc0 : algebraMap κ F a ≠ 0 := (map_ne_zero _).2 ha0
  have hcv : u.valuation (algebraMap κ F a) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hg1 : u.valuation (f * (algebraMap κ F a)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, ha, mul_inv_cancel₀ hcv]
  have hgu : f * (algebraMap κ F a)⁻¹ ∈ u := (u.valuation_le_one_iff _).1 hg1.le
  have hunit : IsUnit (⟨_, hgu⟩ : u) := (u.valuation_eq_one_iff _).2 hg1
  have hrd0 : rd ⟨_, hgu⟩ ≠ 0 := (hunit.map rd).ne_zero
  have hdiv := h6 ⟨_, hgu⟩ hrd0
  have hg0 : f * (algebraMap κ F a)⁻¹ ≠ 0 := mul_ne_zero hf0 (inv_ne_zero hc0)
  have hgdiv : B.IsDivOf κ F (f * (algebraMap κ F a)⁻¹) D := fun V t ht => by
    have hinv : (algebraMap κ F a)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
    rw [map_mul, hfD V t ht, map_inv₀, valuation_eq_one_of_mem_of_inv_mem₂₀ V.1 _ hc0 (V.2.1 a) hinv, inv_one, mul_one]
  have heq : dvF κ (f * (algebraMap κ F a)⁻¹) = D :=
    isDivOf_unique_of_exists_unif₂ huF (isDivOf_principalDivisor hdF hg0) hgdiv
  simp only [heq] at hdiv
  exact ⟨rd ⟨_, hgu⟩, hrd0, hdiv ▸ isDivOf_principalDivisor hdL hrd0⟩

theorem reduction_nsmul_add_principal {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (huF : ∀ V : B.HPlace κ F, ∃ t : F, B.IsUnif V t)
    (hdF : ∀ a : F, a ≠ 0 → ∃ D : B.HDiv κ F, B.IsDivOf κ F a D)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    (n : ℕ) (D E : B.HDiv κ F) (hD : D - n • E ∈ B.Prin κ F) :
    (Finsupp.mapDomain rp D : B.HDiv k L) - n • Finsupp.mapDomain rp E ∈ B.Prin k L := by
  have h := reduction_mem_principal hRd huF hdF hdL hD
  rwa [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul] at h

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
