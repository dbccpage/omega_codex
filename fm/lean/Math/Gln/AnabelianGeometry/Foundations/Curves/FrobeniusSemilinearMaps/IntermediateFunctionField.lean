import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.FunctionFieldAlgebraic
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceDimension

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

theorem intermediate_isFunctionField : IntermediateIsFunctionField := by
  classical
  intro k0 Kt _ _ _ y F hK hy
  have halg := isAlgebraic_rationalBaseField_of_transcendental hK hy
  let ι : F →ₐ[k0] Kt := { F.val.toRingHom with commutes' := fun a => rfl }
  have hι : Function.Injective ι := ι.toRingHom.injective
  let yF : F := ⟨y, mem_C_y F⟩
  have hbase : ∀ K : IntermediateField k0 F, yF ∈ K → ∀ r : RationalBaseField₂ k0 y, algebraMap (RationalBaseField₂ k0 y) F r ∈ K := by
    intro K hK r
    have hle : RationalBaseField₂ k0 y ≤ K.map ι := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact ⟨yF, hK, rfl⟩
    obtain ⟨z, hz, hzr⟩ := hle r.2
    have : algebraMap (RationalBaseField₂ k0 y) F r = z := Subtype.ext hzr.symm
    rw [this]; exact hz
  refine ⟨?_, ⟨yF, ?_, ?_⟩, ?_⟩
  · obtain ⟨S, hS⟩ := hK.1
    have hadj : IntermediateField.adjoin (RationalBaseField₂ k0 y) (S : Set Kt) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hx : x ∈ IntermediateField.adjoin k0 (S : Set Kt) := hS ▸ IntermediateField.mem_top
      have hle : IntermediateField.adjoin k0 (S : Set Kt) ≤
          (IntermediateField.adjoin (RationalBaseField₂ k0 y) (S : Set Kt)).restrictScalars k0 :=
        IntermediateField.adjoin_le_iff.2 (fun s hs => IntermediateField.subset_adjoin (RationalBaseField₂ k0 y) _ hs)
      exact hle hx
    have hKt : FiniteDimensional (RationalBaseField₂ k0 y) Kt := by
      have := IntermediateField.finiteDimensional_adjoin (K := RationalBaseField₂ k0 y) (S := (S : Set Kt))
        (fun x _ => (halg.isAlgebraic x).isIntegral)
      rw [hadj] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    let b := Module.finBasis (RationalBaseField₂ k0 y) F
    refine ⟨insert yF (Finset.univ.image b), ?_⟩
    rw [eq_top_iff]; intro x _
    set K := IntermediateField.adjoin k0 ((insert yF (Finset.univ.image b) : Finset F) : Set F)
    have hyK : yF ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    rw [← b.sum_repr x]
    refine K.sum_mem (fun i _ => ?_)
    rw [Algebra.smul_def]
    exact K.mul_mem (hbase K hyK _) (IntermediateField.subset_adjoin _ _ (by simp))
  · rw [Transcendental, ← isAlgebraic_algHom_iff ι hι]; exact hy
  · set A := IntermediateField.adjoin k0 ({yF} : Set F)
    let φ : RationalBaseField₂ k0 y →+* A := (algebraMap (RationalBaseField₂ k0 y) F).codRestrict A
      (hbase A (IntermediateField.mem_adjoin_simple_self k0 yF))
    let _ : Algebra (RationalBaseField₂ k0 y) A := φ.toAlgebra
    have : IsScalarTower (RationalBaseField₂ k0 y) A F := IsScalarTower.of_algebraMap_eq (fun r => rfl)
    have : Algebra.IsAlgebraic (RationalBaseField₂ k0 y) F := Algebra.IsAlgebraic.of_injective F.val F.val.injective
    exact Algebra.IsAlgebraic.extendScalars φ.injective
  · intro a ha
    have : IsAlgebraic k0 (ι a) := (isAlgebraic_algHom_iff ι hι).2 ha
    obtain ⟨c, hc⟩ := hK.2.2 _ this
    exact ⟨c, hι (by rw [← hc]; exact ι.commutes c)⟩

end InverseFrobeniusLinearOrders
end G
end PadicSections
