import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem exists_place_notMem_of_transcendental (z : Y) (hz : Transcendental k z) : ∃ V : B.HPlace k Y, z ∉ V.1 := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  set A : Subring Y := (Algebra.adjoin k ({z⁻¹} : Set Y)).toSubring with hA
  have hwA : z⁻¹ ∈ A := Algebra.subset_adjoin rfl
  set I : Ideal A := Ideal.span {⟨z⁻¹, hwA⟩} with hI
  have hI : I ≠ ⊤ := by
    intro htop
    rw [hI, Ideal.span_singleton_eq_top] at htop
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp htop
    have hc' : z⁻¹ * (c : Y) = 1 := congrArg Subtype.val hc
    have hcm : (c : Y) ∈ Algebra.adjoin k ({z⁻¹} : Set Y) := c.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hcm
    obtain ⟨q, hq⟩ := hcm
    apply hz
    have halg : IsAlgebraic k z⁻¹ := by
      refine ⟨X * q - 1, ?_, ?_⟩
      · intro h0
        have := congrArg (fun r => r.coeff 0) h0
        simp at this
      · simp only [map_sub, map_mul, aeval_X, map_one]
        rw [show aeval z⁻¹ q = (c : Y) from hq, hc', sub_self]
    simpa using halg.inv
  obtain ⟨V, hVA, hVI⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hwV : z⁻¹ ∈ V.nonunits := hVI ⟨⟨z⁻¹, hwA⟩, Ideal.subset_span rfl, rfl⟩
  have hzV : z ∉ V := (V.inv_mem_nonunits_iff.mp hwV).resolve_left hz0
  refine ⟨⟨V, fun c => hVA (Subalgebra.algebraMap_mem _ c), ?_⟩, hzV⟩
  rintro rfl
  exact hzV trivial

end

end G
end PadicSections
