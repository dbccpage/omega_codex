import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

theorem finiteDimensional_adjoin_simple_intermediateField {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (hfun : B.IsFunField k K2)
    (hsep : Algebra.IsSeparable (adjoin k {y}) K2) : FiniteDimensional (adjoin k {y}) K2 := by
  obtain ⟨G, hG⟩ := hfun.1
  have hA : adjoin (adjoin k {y}) (G : Set K2) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ adjoin k (G : Set K2) := hG ▸ trivial
    have hle : adjoin k (G : Set K2) ≤ (adjoin (adjoin k {y}) (G : Set K2)).restrictScalars k :=
      adjoin_le_iff.2 (fun g hg => subset_adjoin (adjoin k {y}) (G : Set K2) hg)
    exact hle hx
  have : FiniteDimensional (adjoin k {y}) (adjoin (adjoin k {y}) (G : Set K2)) :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsSeparable.isSeparable (adjoin k {y}) x).isIntegral)
  rw [hA] at this
  exact (topEquiv : (⊤ : IntermediateField (adjoin k {y}) K2) ≃ₐ[adjoin k {y}] K2).toLinearEquiv.finiteDimensional

theorem minpolyRootsSet_subset_normalClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (hsep : Algebra.IsSeparable (adjoin k {y}) K2) :
    letI := (adjoinToClosure K2 k y).toAlgebra
    minpolyRootsSet K2 k y ⊆ (normalClosure (adjoin k {y}) K2 (Cl K') : Set (Cl K')) := by
  letI := (adjoinToClosure K2 k y).toAlgebra
  rintro z ⟨x, hx⟩
  have hint := (Algebra.IsSeparable.isSeparable (adjoin k {y}) x).isIntegral
  have hz : z ∈ (minpoly (adjoin k {y}) x).rootSet (Cl K') := by
    rw [mem_rootSet']
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
    rw [aeval_def, ← eval_map]
    exact hx
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (Cl K') x] at hz
  obtain ⟨f, rfl⟩ := hz
  exact f.fieldRange_le_normalClosure ⟨x, rfl⟩

end KummerReductionSourceData
end G
end PadicSections
