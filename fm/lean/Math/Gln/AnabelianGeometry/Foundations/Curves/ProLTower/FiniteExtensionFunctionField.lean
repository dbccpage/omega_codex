import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace LevelFunctionFieldAlgebraic

variable {k F T : Type} [Field k] [Field F] [Field T] [Algebra k F] [Algebra F T] [Algebra k T]
  [IsScalarTower k F T]

theorem alg_T [Algebra.IsAlgebraic F T] (t : F)
    (ht : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) F) (e : T) :
    IsAlgebraic (IntermediateField.adjoin k {algebraMap F T t}) e := by
  let S := IntermediateField.adjoin k {t}
  let S' := IntermediateField.adjoin k {algebraMap F T t}
  let φ : F →ₐ[k] T := IsScalarTower.toAlgHom k F T
  have hmap : S.map φ = S' := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let ψ : S →+* S' := ((IntermediateField.equivMap S φ).trans
    (IntermediateField.equivOfEq hmap)).toRingEquiv.toRingHom
  have : Algebra.IsAlgebraic S T := Algebra.IsAlgebraic.trans (R := S) (S := F) (A := T)
  let _ : Algebra S S' := ψ.toAlgebra
  have : IsScalarTower S S' T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Algebra.IsAlgebraic.isAlgebraic (R := S) e).tower_top S'

theorem cl_k (hk : IsAlgClosed k) (a : T) (ha : IsAlgebraic k a) :
    a ∈ Set.range (algebraMap k T) := by
  have hfd := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {a})
  have hm := IntermediateField.mem_adjoin_simple_self k a
  rw [hb] at hm
  exact IntermediateField.mem_bot.1 hm

theorem isFunField_of_finiteDimensional₂ [Algebra.IsAlgebraic F T] (hk : IsAlgClosed k) (hF : IsFunField k F)
    (E : IntermediateField F T) [FiniteDimensional F E] : IsFunField k (E.restrictScalars k) := by
  obtain ⟨hF1, ⟨t, ht, hta⟩, -⟩ := hF
  have hE1 : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.1 hF1
  have hE3 : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k F _
  have hc : ∀ c : k, ((algebraMap k E c : E) : T) = algebraMap k T c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E c]
    exact (IsScalarTower.algebraMap_apply k F T c).symm
  let eE : E ≃ₐ[k] E.restrictScalars k :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (hc c) }
  have hE2 : Algebra.EssFiniteType k (E.restrictScalars k) :=
    (Algebra.EssFiniteType.iff_of_algEquiv eE).1 hE3
  exact PadicSections.G.SubfieldIsFunctionField.isFunField_sub (E.restrictScalars k)
    (IntermediateField.essFiniteType_iff.1 hE2) (algebraMap F T t) (E.algebraMap_mem t)
    ((transcendental_algebraMap_iff (algebraMap F T).injective).2 ht)
    (fun e _ => alg_T t hta e) (fun a _ ha => cl_k hk a ha)

end LevelFunctionFieldAlgebraic

end PadicSections.G.Mv
