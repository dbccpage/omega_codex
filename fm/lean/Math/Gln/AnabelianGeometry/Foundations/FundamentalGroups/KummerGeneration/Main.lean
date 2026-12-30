import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.RootsInLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.LayerInRoots

namespace PadicSections
namespace G
namespace TowerGaloisKummerLayer

open B

theorem gal (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)) : IsGalois F (twT K F E l S) := by
  unfold twT
  have : ∀ i : {E' : IntermediateField F E // FiniteDimensional F E' ∧ IsGalois F E' ∧
      (∃ a : ℕ, Module.finrank F E' = l ^ a) ∧ twUnramOff K F E S E'}, Normal F i.1 :=
    fun i => i.2.2.1.to_normal
  have : ∀ i : {E' : IntermediateField F E // FiniteDimensional F E' ∧ IsGalois F E' ∧
      (∃ a : ℕ, Module.finrank F E' = l ^ a) ∧ twUnramOff K F E S E'}, Algebra.IsSeparable F i.1 :=
    fun i => i.2.2.1.to_isSeparable
  exact IsGalois.mk

theorem towerGaloisKummerGenerated_holds : UltralimitFunctionField.TowerGaloisKummerGenerated := by
  intro K F E _ _ _ _ _ l S _ _ _ hA hl hlK _
  have : IsGalois F (twT K F E l S) := gal K F E l S
  have : NeZero (l : K) := ⟨hlK⟩
  obtain ⟨ζK, hζK⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K l
  have hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) (algebraMap K F ζK)) l :=
    hζK.map_of_injective (f := (algebraMap F (twT K F E l S)).comp (algebraMap K F))
      (RingHom.injective _)
  have hlF : (l : F) ≠ 0 := by
    rw [← map_natCast (algebraMap K F)]; exact (map_ne_zero _).mpr hlK
  refine ⟨inferInstance, fun j => le_antisymm (FrattiniLayerLeAdjoinRoots.sub_dir hζ hl.pos hlF j)
    (FrattiniLayerGenerators.sup_dir hζ hl.pos j)⟩

end TowerGaloisKummerLayer
end G
end PadicSections
