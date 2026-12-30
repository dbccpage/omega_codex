import Mathlib

noncomputable section

namespace PadicSections.G.Mv

namespace TowerPrimitiveElement

open IntermediateField

theorem prim {F T : Type} [Field F] [Field T] [Algebra F T] [IsGalois F T] (J : Finset T) :
    ∃ θ : T, IsIntegral F θ ∧ ∀ x ∈ J, ∃ Q : Polynomial F, Polynomial.aeval θ Q = x := by
  let E := IntermediateField.adjoin F (J : Set T)
  have hint : ∀ x ∈ (J : Set T), IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  haveI : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E T
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hαi : IsAlgebraic F α := Algebra.IsAlgebraic.isAlgebraic α
  refine ⟨(α : T), Algebra.IsIntegral.isIntegral _, fun x hx => ?_⟩
  have hy : (⟨x, IntermediateField.subset_adjoin F _ hx⟩ : E) ∈ (F⟮α⟯).toSubalgebra := by
    rw [hα]; exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨Q, hQ⟩ := hy
  refine ⟨Q, ?_⟩
  have h1 := Polynomial.aeval_algHom_apply E.val α Q
  have h2 : (Polynomial.aeval α Q : E) = ⟨x, IntermediateField.subset_adjoin F _ hx⟩ := hQ
  rw [h2] at h1
  exact h1

end TowerPrimitiveElement

end PadicSections.G.Mv
