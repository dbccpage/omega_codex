import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.ExplicitFunction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F]
  [Algebra L F] {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}

theorem constantReduction_divisorClass_aux (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ ϖ' : κ} (hϖ' : ϖ' ≠ 0) (h1 : w.valuation ϖ' < 1)
    (hlt : w.valuation ϖ < w.valuation ϖ') (n : ℕ) (f₁ f : u) :
    ∃ F₂ : u, rd F₂ = n * rd f₁ ∧ (1 + algebraMap κ F ϖ * (f : F)) ≠ 0 ∧ (f₁ = 0 → f = 0 → F₂ = 0) ∧
      (1 : F) + algebraMap κ F ϖ' * (F₂ : F) = (1 + algebraMap κ F ϖ' * (f₁ : F)) ^ n / (1 + algebraMap κ F ϖ * (f : F)) := by
  have := hR.2.1
  have hϖlt : w.valuation ϖ < 1 := hlt.trans h1
  have hq : w.valuation (ϖ / ϖ') < 1 := by
    rw [map_div₀]
    have hpos : 0 < w.valuation ϖ' := by rw [zero_lt_iff]; simpa using hϖ'
    exact (div_lt_one₀ hpos).2 hlt
  let A' : u := ⟨_, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 h1.le)⟩
  let A0 : u := ⟨_, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 hϖlt.le)⟩
  let Aq : u := ⟨_, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 hq.le)⟩
  have r' : rd A' = 0 := reduction_of_constant hR h1
  have r0 : rd A0 = 0 := reduction_of_constant hR hϖlt
  have rq : rd Aq = 0 := reduction_of_constant hR hq
  set U : u := 1 + A0 * f with hU
  have rU : rd U = 1 := by rw [hU, map_add, map_mul, r0]; simp
  have hUu : IsUnit U := isUnit_of_map_unit rd _ (by rw [rU]; exact isUnit_one)
  set X : u := 1 + A' * f₁ with hX
  have rX : rd X = 1 := by rw [hX, map_add, map_mul, r']; simp
  refine ⟨((∑ i ∈ Finset.range n, X ^ i) * f₁ - Aq * f) * ↑(hUu.unit⁻¹), ?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_sub, map_mul, map_mul, rq, map_sum]
    have : rd ↑(hUu.unit⁻¹) = 1 := by
      have h := congrArg rd hUu.unit.inv_mul
      rw [map_mul, map_one] at h
      have hv : rd (hUu.unit : u) = 1 := by simpa using rU
      rw [hv, mul_one] at h; exact h
    rw [this]; simp [rX]
  · intro h0
    have hUF : ((U : u) : F) = 0 := by simpa [hU, A0] using h0
    exact hUu.ne_zero (Subtype.ext hUF)
  · rintro rfl rfl; simp
  · have hUF : ((U : u) : F) ≠ 0 := fun h => hUu.ne_zero (Subtype.ext h)
    have hinv : ((↑(hUu.unit⁻¹) : u) : F) = ((U : u) : F)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc ((↑(hUu.unit⁻¹) : u) : F) * ((U : u) : F) = ((↑(hUu.unit⁻¹) * ↑hUu.unit : u) : F) := by
            rw [IsUnit.unit_spec]; rfl
        _ = 1 := by rw [Units.inv_mul]; rfl
    have hg := geom_sum_mul (X : u) n
    have hgF : (∑ i ∈ Finset.range n, ((X : u) : F) ^ i) * (((X : u) : F) - 1) = ((X : u) : F) ^ n - 1 := by
      have := congrArg (fun z : u => (z : F)) hg; simpa using this
    have hϖ'F : algebraMap κ F ϖ' ≠ 0 := by simpa using hϖ'
    have hXF : ((X : u) : F) = 1 + algebraMap κ F ϖ' * (f₁ : F) := by simp [hX, A']
    have hUF' : ((U : u) : F) = 1 + algebraMap κ F ϖ * (f : F) := by simp [hU, A0]
    have hqF : ((Aq : u) : F) * algebraMap κ F ϖ' = algebraMap κ F ϖ := by
      simp only [Aq]; rw [← map_mul, div_mul_cancel₀ _ hϖ']
    have hX1 : ((X : u) : F) - 1 = algebraMap κ F ϖ' * (f₁ : F) := by rw [hXF]; ring
    have hXn : ((X : u) : F) ^ n = 1 + (∑ i ∈ Finset.range n, ((X : u) : F) ^ i) * (algebraMap κ F ϖ' * (f₁ : F)) := by
      rw [← hX1, hgF]; ring
    push_cast
    rw [hinv, ← hXF, ← hUF', eq_div_iff hUF, hXn]
    have key : ∀ A : F, (1 + algebraMap κ F ϖ' * (A * ((U : u) : F)⁻¹)) * ((U : u) : F) =
        ((U : u) : F) + algebraMap κ F ϖ' * A := by
      intro A; field_simp
    rw [key, hUF']
    linear_combination (-(f : F)) * hqF
end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
