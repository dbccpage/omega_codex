import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.IntegralElements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational

noncomputable section

open Classical

namespace PadicSections.G.TopOfRange

open PadicSections.B

variable {k E F' : Type} [Field k] [Field E] [Field F'] [Algebra k E] [Algebra k F']

theorem top_of_range (hE : IsFunField k E) (hF : IsFunField k F') (b : F' →ₐ[k] E)
    (R : ValuationSubring E) (hR : ∀ f, b f ∈ R) : R = ⊤ := by
  obtain ⟨-, ⟨y, hy, -⟩, -⟩ := hF
  have hby : Transcendental k (b y) := by
    intro h
    exact hy ((isAlgebraic_algHom_iff b b.toRingHom.injective).mp h)
  have halg := PadicSections.G.KummerReductionSourceData.isAlgebraic_adjoin_of_isFunField hE (b y) hby
  have hS : ∀ x ∈ IntermediateField.adjoin k {b y}, x ∈ R := by
    intro x hx
    have hle : IntermediateField.adjoin k {b y} ≤ b.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := hle hx
    exact hR f
  ext z
  simp only [ValuationSubring.mem_top, iff_true]
  exact PadicSections.G.IntegralMemValuationRing.mem_of_integral R _ hS z (halg.isAlgebraic z).isIntegral

end PadicSections.G.TopOfRange
