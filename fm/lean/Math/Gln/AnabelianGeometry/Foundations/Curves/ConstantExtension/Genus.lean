import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussRingReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem isGenus_iff_of_isModel (hM : UltralimitFunctionField.IsModel k1 KK F1 F) (g : ℤ) : IsGenus k1 F1 g ↔ IsGenus KK F g := by
  have hdj := linearIndependent_algebraMap_model hM
  obtain ⟨hk1, hKK, hF1, hF, htop, -, -⟩ := hM
  have := hk1
  have := hKK
  have hc : ∀ c : k1, algebraMap KK F (algebraMap k1 KK c) = algebraMap F1 F (algebraMap k1 F1 c) := by
    intro c
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have fwd := fun g hg => genusInvariantUnderConstantExtension_main k1 KK F1 F hc hdj htop hF1 g hg
  constructor
  · exact fwd g
  · intro hg
    obtain ⟨g1, hg1⟩ := PadicSections.K.exists_isGenus_of_isFunField k1 F1 hF1
    have h2 := fwd _ hg1
    have := PadicSections.K.GaussRingReduction₂.genus_unique h2 hg
    rw [← this]
    exact hg1

end G
end PadicSections
