import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtensionExistence
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtensionUniqueness

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem place_extension_of_linearDisjoint
    (hDj : ∀ (ι : Type) (b : ι → F1), LinearIndependent k1 b →
      LinearIndependent KK (fun i => algebraMap F1 F (b i))) :
    PadicSections.G.UltralimitFunctionField.C1 k1 KK F1 F := by
  rintro ⟨hk1, -, hF1, -, hgen, -⟩
  haveI := hk1
  refine ⟨fun x => ?_, fun V => ?_⟩
  · obtain ⟨V, hV⟩ := exists_place_comap_eq_of_linearDisjoint hDj x
    exact ⟨V, hV, fun W hW => place_eq_of_comap_eq_of_constant_extension hF1 hgen x W V hW hV⟩
  · by_cases htop : V.1.comap (algebraMap F1 F) = ⊤
    · left
      intro a
      have : a ∈ V.1.comap (algebraMap F1 F) := htop ▸ ValuationSubring.mem_top a
      exact this
    · right
      refine ⟨⟨V.1.comap (algebraMap F1 F), fun c => ?_, htop⟩, rfl⟩
      show algebraMap F1 F (algebraMap k1 F1 c) ∈ V.1
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k1 KK F]
      exact V.2.1 _

end G
end PadicSections
