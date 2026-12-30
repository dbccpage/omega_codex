import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Resolvent
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.UnramifiedConverse
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Statements

noncomputable section

namespace PadicSections
namespace G

open B

theorem isAlgebraic_top_of_isScalarTower {L F A : Type} [Field L] [Field F] [Field A] [Algebra L F] [Algebra L A]
    [Algebra F A] (hT : IsScalarTower L F A) (h : Algebra.IsAlgebraic L A) :
    Algebra.IsAlgebraic F A :=
  Algebra.IsAlgebraic.tower_top (K := L) F

theorem kummerCharacterSurjective_of_layer_of_unramified (hLay : LayerTowerEqTower) (hUnr : TowerUnramifiedOutside) : KummerCharacterSurjective := by
  intro k L A _ _ _ _ _ l S hB z hz H hH c
  letI := layerConstantAlgebra H
  intro ch hker
  obtain ⟨hk, hLf, hAc, hAlg, hl, hlk⟩ := hB
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hζ := isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c
  obtain ⟨y, hy0, hy⟩ := exists_resolvent_eigenvector_tower_of_isOpen_ker hl hz c H hH ch hker
  have hfix : y ^ (l ^ c) ∈ IntermediateField.fixedField H := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [map_pow, hy ⟨g, hg⟩, mul_pow, ← pow_mul, pow_mul', hζ.pow_eq_one, one_pow, one_mul]
  have hne : (⟨y ^ (l ^ c), hfix⟩ : towerLayerField H) ≠ 0 := by
    intro h0
    exact pow_ne_zero _ hy0 (congrArg Subtype.val h0)
  let fU : (towerLayerField H)ˣ := Units.mk0 _ hne
  refine ⟨fU, ?_, ?_⟩
  · letI := layerAmbientAlgebra H
    have hAlgF : Algebra.IsAlgebraic (towerLayerField H) A :=
      isAlgebraic_top_of_isScalarTower (L := L) (F := towerLayerField H) (A := A) (IsScalarTower.of_algebraMap_eq fun _ => rfl) hAlg
    have hmem : (y : A) ∈ twT k (towerLayerField H) A l (layerPlaces₂ H) :=
      (hLay k L A l S ⟨hk, hLf, hAc, hAlg, hl, hlk⟩ H hH (y : A)).mpr y.2
    exact mem_kummerUnits_of_root_mem_tower hUnr hk hAc hAlgF (isFunField_openLayer hk hLf H hH) (layerPlaces₂ H) hl hlk c fU
      (y : A) rfl hmem
  · intro h Y hY
    have hYy : Y ^ (l ^ c) = y ^ (l ^ c) := hY
    obtain ⟨i, rfl⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq hζ hy0 hYy
    rw [map_mul, map_pow, tower_aut_fixes_const, hy h]
    ring

end G
end PadicSections

end
