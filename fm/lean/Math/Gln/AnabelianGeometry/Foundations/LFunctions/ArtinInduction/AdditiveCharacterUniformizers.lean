import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.AdditiveCharacter

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem artEnv_of (hWD : WeilDifferentialExists) : ArtEnv := by
  intro l _ ka K _ _ _ _ hK
  obtain ⟨g, K0, om, hW⟩ := hWD ka K hK
  obtain ⟨ψ, hψ⟩ := psiEx_holds l ka
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := hW.2.2.1
  choose t ht using hu
  have ht0 : ∀ V, t V ≠ 0 := fun V h0 => B.Voc_unif_ne_zero V (ht V) (by rw [h0, map_zero])
  exact ⟨g, K0, om, ψ, fun V => Units.mk0 (t V) (ht0 V), hK, hW, hψ, fun V => ht V⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
