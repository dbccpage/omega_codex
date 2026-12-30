import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DimensionBound
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.PrincipalDivisors

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem exists_zero_of_transcendental {z : FE} (hz : Transcendental E z) :
    ∃ V : HPlace E FE, V.1.valuation z < 1 := by
  let A : Subring FE := (Algebra.adjoin E ({z} : Set FE)).toSubring
  have hzA : z ∈ A := Algebra.subset_adjoin rfl
  let I : Ideal A := Ideal.span {⟨z, hzA⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ : ∃ w : A, (⟨z, hzA⟩ : A) * w = 1 := ⟨u.inv, by rw [← hu]; exact u.mul_inv⟩
    have hwA : (w : FE) ∈ Algebra.adjoin E ({z} : Set FE) := w.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hwA
    obtain ⟨p, hp⟩ := hwA
    have h1 : z * (w : FE) = 1 := congrArg Subtype.val hw
    have h2 : Polynomial.aeval z (Polynomial.X * p - 1) = 0 := by
      rw [map_sub, map_mul, Polynomial.aeval_X, map_one]
      change z * (Polynomial.aeval z) p - 1 = 0
      rw [show (Polynomial.aeval z) p = (w : FE) from hp, h1, sub_self]
    have h3 : Polynomial.X * p - 1 ≠ 0 := by
      intro h
      have := congrArg (Polynomial.coeff · 0) h
      simp at this
    exact hz ⟨_, h3, h2⟩
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hzB : z ∈ B.nonunits := hIB ⟨⟨z, hzA⟩, Ideal.subset_span rfl, rfl⟩
  have hv : B.valuation z < 1 := (ValuationSubring.mem_nonunits_iff B).1 hzB
  have hE : ∀ c : E, algebraMap E FE c ∈ B := fun c => hAB (Subalgebra.algebraMap_mem _ c)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz (isAlgebraic_zero)
  have hne : B ≠ ⊤ := by
    rintro rfl
    rcases (ValuationSubring.mem_nonunits_iff_or _).1 hzB with h | h
    · exact hz0 h
    · exact h (ValuationSubring.mem_top _)
  exact ⟨⟨B, hE, hne⟩, hv⟩

theorem const_of_mem_riemannRochSpace_zero (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) {f : FE}
    (hf : f ∈ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (0 : HDiv E FE)) : ∃ c : E, algebraMap E FE c = f := by
  by_cases ha : IsAlgebraic E f
  · exact hF.2.2 f ha
  · exfalso
    obtain ⟨V, hV⟩ := exists_zero_of_transcendental (transcendental_inv_of_transcendental₂ ha)
    obtain ⟨⟨t, ht, -⟩, -⟩ := hP V
    have h1 : V.1.valuation f ≤ 1 := by
      have := hf V t ht
      simpa using this
    have hf0 : f ≠ 0 := by rintro rfl; exact ha isAlgebraic_zero
    have hv0 : V.1.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 hf0
    rw [map_inv₀] at hV
    have h2 : (1 : _) = V.1.valuation f * (V.1.valuation f)⁻¹ := (mul_inv_cancel₀ hv0).symm
    have h3 : V.1.valuation f * (V.1.valuation f)⁻¹ ≤ 1 * (V.1.valuation f)⁻¹ :=
      mul_le_mul' h1 le_rfl
    rw [one_mul, ← h2] at h3
    exact absurd (lt_of_le_of_lt h3 hV) (lt_irrefl 1)

theorem riemannRochSpace_zero_eq_span_one₂ (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) :
    PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (0 : HDiv E FE) = E ∙ (1 : FE) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨c, rfl⟩ := const_of_mem_riemannRochSpace_zero hF hP hf
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact one_InL le_rfl

theorem finrank_riemannRochSpace_zero (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) :
    Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (0 : HDiv E FE)) = 1 := by
  rw [riemannRochSpace_zero_eq_span_one₂ hF hP]
  exact finrank_span_singleton one_ne_zero

theorem finiteDimensional_riemannRochSpace (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (D : HDiv E FE) :
    FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) := by
  have h0 : FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (0 : HDiv E FE)) := by
    rw [riemannRochSpace_zero_eq_span_one₂ hF hP]; infer_instance
  let Dp : HDiv E FE := Finsupp.mapRange (fun n => max n 0) (by simp) D
  have hDp : 0 ≤ Dp := Finsupp.le_def.2 (fun V => by simp [Dp])
  have hle : D ≤ Dp := Finsupp.le_def.2 (fun V => by simp [Dp])
  have := (finrank_le_add_deg_sub_deg hP hDp h0).1
  exact Submodule.finiteDimensional_of_le (PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono hle)

end H
end PadicSections
