import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Invariance
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.SpecializationAtPlace

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem section_ratio_mem_field (hC0 : C0) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω) (y : T.M)
    (hfl : ∀ a ∈ T.fl y, a ∈ F) {n : ℕ} {A : T.M} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A)
    (f g : T.M → Ω) (hf : f ∈ T.Sec (k0 K k Ω) n A) (hg : g ∈ T.Sec (k0 K k Ω) n A) (hfy : f y ≠ 0) :
    g y / f y ∈ F := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hR := (hS0b p K k Ω hp hU h T hT (k0 K k Ω) hCl n A g hn hA hg).2.2.2 f hf
  have h1 := (hR.1 y hfy).1
  have hle : k0 K k Ω ⊔ T.fl y ≤ F.restrictScalars K :=
    sup_le (constants_le_restrictScalars F) (fun b hb => hfl b hb)
  exact hle h1

theorem valuation_le_of_specialization_ne_zero (hC0 : C0) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω) (y : T.M)
    {n : ℕ} {A : T.M} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A)
    (f g : T.M → Ω) (hf : f ∈ T.Sec (k0 K k Ω) n A) (hg : g ∈ T.Sec (k0 K k Ω) n A)
    (c : Ω) (α β : F) (hα : f y = c * α) (hβ : g y = c * β) (V : HPlace k F) (s : Sp Ω)
    (hs : s.IsSpecializationOver (k0 K k Ω)) (hsV : ∀ x : F, (x : Ω) ∈ s.w → x ∈ V.1)
    (hred : f (T.red s y) ≠ 0) : V.1.valuation β ≤ V.1.valuation α := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hSf := hS0b p K k Ω hp hU h T hT (k0 K k Ω) hCl n A f hn hA hf
  have hfy : f y ≠ 0 := fun h0 => hred (hSf.2.2.1 s y hs h0)
  have hR := (hS0b p K k Ω hp hU h T hT (k0 K k Ω) hCl n A g hn hA hg).2.2.2 f hf
  obtain ⟨hw, -⟩ := hR.2 s y hs hred
  have hc : c ≠ 0 := by rintro rfl; exact hfy (by rw [hα, zero_mul])
  have hα0 : α ≠ 0 := by rintro rfl; exact hfy (by rw [hα]; simp)
  have heq : ((β / α : F) : Ω) = (g / f) y := by
    rw [Pi.div_apply, hα, hβ, IntermediateField.coe_div]
    field_simp
  have hmem : β / α ∈ V.1 := hsV _ (by rw [heq]; exact hw)
  have hv := (V.1.valuation_le_one_iff _).2 hmem
  rw [map_div₀] at hv
  have hpos : 0 < V.1.valuation α :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hα0))
  exact (div_le_one₀ hpos).1 hv

end PadicSections.G.ZarhinThetaJacobians
