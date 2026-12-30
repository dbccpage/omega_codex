import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.ClosedExtension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem existsGenericEmbeddings_holds : existsGenericEmbeddings := by
  intro κ₀ L _ _ _ _ g hL
  obtain ⟨x0, hx, halg⟩ := hL.2.1
  obtain ⟨Ω, _, _, _, t, ht, htalg⟩ := exists_algClosed_algebraic_over_independent κ₀ (g + 1)
  choose e he using fun i : Fin g => exists_algHom_map_generator_eq_transcendental x0 hx halg (t (Fin.castSucc i)) (ht.transcendental _)
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, t, x0, ht, htalg, halg, e, he⟩

theorem of_H0g (hH : independentPointsH0One) : PicardDivisibilityImplication := picardDivisibilityImplication_of_genericEmbeddings existsGenericEmbeddings_holds hH

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
