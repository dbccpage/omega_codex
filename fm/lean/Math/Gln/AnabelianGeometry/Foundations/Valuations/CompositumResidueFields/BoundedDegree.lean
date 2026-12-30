import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.NormalClosureDegree
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.InNormalClosure

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

theorem galoisClosureBoundedDegree_proof : GaloisClosureBoundedDegree := by
  intro p K' _ K2 k _ _ y hB
  let := (adjoinToClosure K2 k y).toAlgebra
  have hsep := hB.2.2.2.2.2.2
  have : FiniteDimensional (adjoin k {y}) K2 := finiteDimensional_adjoin_simple_intermediateField K2 k y hB.2.2.2.1 hsep
  obtain ⟨D, hD⟩ := exists_natDegree_bound_normalClosure (adjoin k {y}) K2 (Cl K')
  refine ⟨D, fun n => ?_⟩
  letI := compositumAlgebra K2 k y p n
  intro x hx
  let g : K2 →ₐ[k] galoisConstantCompositum K2 k y p n :=
    { toRingHom := (algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)).comp
        (IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom
      commutes' := fun _ => rfl }
  let ψ : adjoin k {y} →+* galoisConstantCompositum K2 k y p n :=
    g.toRingHom.comp (algebraMap (adjoin k {y}) K2)
  have hx' : (x : Cl K') ∈ galoisClosureOverAdjoin K2 k y := hx
  obtain ⟨m, hm0, hmD, hm⟩ := hD (x : Cl K') (galoisClosure_le_normalClosure K2 k y hsep hx')
  refine ⟨m.map ψ, Polynomial.map_ne_zero hm0, ?_, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective ψ.injective]
    exact hmD
  · intro i
    rw [coeff_map]
    have h1 : g (m.coeff i : K2) ∈ (adjoin k {y}).map g := ⟨_, (m.coeff i).2, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    exact h1
  · apply Subtype.ext
    rw [eval_map]
    have h2 := Polynomial.hom_eval₂ m ψ (galoisConstantCompositum K2 k y p n).val.toRingHom x
    show (galoisConstantCompositum K2 k y p n).val.toRingHom (eval₂ ψ x m) = 0
    rw [h2]
    rw [aeval_def] at hm
    exact hm

end KummerReductionSourceData
end G
end PadicSections
