import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.PicardCounts
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.AdjoinSpan

noncomputable section

namespace PadicSections
namespace G
namespace FiniteExtensionModel

open IntermediateField B

variable {k1 K L1 L A E1 : Type} [Field k1] [Field K] [Field L1] [Field L] [Field A] [Field E1]
  [Algebra k1 K] [Algebra k1 L1] [Algebra L1 L] [Algebra k1 L] [Algebra K L]
  [IsScalarTower k1 K L] [IsScalarTower k1 L1 L] [Algebra L A] [Algebra L1 E1]
  [FiniteDimensional L1 E1]

theorem fd (j : E1 →+* A)
    (hj : ∀ x : L1, j (algebraMap L1 E1 x) = algebraMap L A (algebraMap L1 L x)) :
    FiniteDimensional L (adjoin L (Set.range j)) := by
  have hV : FiniteDimensional L (Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1))) :=
    FiniteDimensional.span_of_finite L (Set.finite_range _)
  have hle : (adjoin L (Set.range j)).toSubalgebra.toSubmodule ≤
      Submodule.span L (Set.range (j ∘ Module.finBasis L1 E1)) :=
    fun x hx => AdjoinLeSpan.adj_le_span j hj x hx
  exact Submodule.finiteDimensional_of_le hle

def jE (j : E1 →+* A) : E1 →+* adjoin L (Set.range j) :=
  j.codRestrict (adjoin L (Set.range j)).toSubfield fun y => subset_adjoin L _ ⟨y, rfl⟩

@[simp] theorem coe_extensionModelEmbedding (j : E1 →+* A) (y : E1) : ((jE (L := L) j y : adjoin L (Set.range j)) : A) = j y := rfl

theorem model (hM : UltralimitFunctionField.IsModel k1 K L1 L) (j : E1 →+* A)
    (hj : ∀ x : L1, j (algebraMap L1 E1 x) = algebraMap L A (algebraMap L1 L x)) :
    letI : Algebra K (adjoin L (Set.range j)) := ((algebraMap L _).comp (algebraMap K L)).toAlgebra
    letI : Algebra E1 (adjoin L (Set.range j)) := (jE j).toAlgebra
    letI : Algebra k1 (adjoin L (Set.range j)) := ((algebraMap L _).comp (algebraMap k1 L)).toAlgebra
    letI : Algebra k1 E1 := ((algebraMap L1 E1).comp (algebraMap k1 L1)).toAlgebra
    ∃ (_ : IsScalarTower k1 K (adjoin L (Set.range j))) (_ : IsScalarTower k1 E1 (adjoin L (Set.range j))),
      UltralimitFunctionField.IsModel k1 K E1 (adjoin L (Set.range j)) := by
  set E := adjoin L (Set.range j) with hEdef
  let iKE : Algebra K E := ((algebraMap L _).comp (algebraMap K L)).toAlgebra
  let iE1E : Algebra E1 E := (jE j).toAlgebra
  let ik1E : Algebra k1 E := ((algebraMap L _).comp (algebraMap k1 L)).toAlgebra
  let ik1E1 : Algebra k1 E1 := ((algebraMap L1 E1).comp (algebraMap k1 L1)).toAlgebra
  have towerExtension₂ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t1 : IsScalarTower k1 K E := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap L E (algebraMap k1 L c) = algebraMap L E (algebraMap K L (algebraMap k1 K c))
    rw [IsScalarTower.algebraMap_apply k1 K L c]
  have hE1L : ∀ y : L1, algebraMap E1 E (algebraMap L1 E1 y) = algebraMap L E (algebraMap L1 L y) :=
    fun y => Subtype.ext (hj y)
  have t2 : IsScalarTower k1 E1 E := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap L E (algebraMap k1 L c) = algebraMap E1 E (algebraMap L1 E1 (algebraMap k1 L1 c))
    rw [hE1L, IsScalarTower.algebraMap_apply k1 L1 L c]
  refine ⟨t1, t2, ?_⟩
  obtain ⟨hk1, hK, hL1, hL, htop, t, ht⟩ := hM
  have tk1 : IsScalarTower k1 L1 E1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfd : FiniteDimensional L E := fd j hj
  refine ⟨hk1, hK, PadicSections.G.UltralimitFunctionField.isFunField_of_finiteDimensional₄ (M := L1) hk1 hL1, PadicSections.G.UltralimitFunctionField.isFunField_of_finiteDimensional₄ (M := L) hK hL, ?_, ?_⟩
  · set S := adjoin K (Set.range (algebraMap E1 E))
    have hA : ∀ y : L, algebraMap L E y ∈ S := by
      let P : IntermediateField K L := S.comap (IsScalarTower.toAlgHom K L E)
      have hP : adjoin K (Set.range (algebraMap L1 L)) ≤ P := by
        rw [adjoin_le_iff]
        rintro _ ⟨y, rfl⟩
        show algebraMap L E (algebraMap L1 L y) ∈ S
        rw [← hE1L]
        exact subset_adjoin K _ ⟨_, rfl⟩
      rw [htop] at hP
      intro y
      exact hP (IntermediateField.mem_top (x := y))
    let T : Subfield A := S.toSubfield.map E.val.toRingHom
    have hET : E.toSubfield ≤ T := by
      rw [hEdef, adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro a (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨algebraMap L E y, hA y, rfl⟩
      · exact ⟨algebraMap E1 E y, subset_adjoin K _ ⟨y, rfl⟩, rfl⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨z, hz, hzx⟩ := hET x.2
    have : z = x := Subtype.ext hzx
    exact this ▸ hz
  · refine ⟨algebraMap L1 E1 t, ?_⟩
    rw [hE1L, transcendental_algebraMap_iff (algebraMap L E).injective]
    exact ht

end FiniteExtensionModel
end G
end PadicSections
