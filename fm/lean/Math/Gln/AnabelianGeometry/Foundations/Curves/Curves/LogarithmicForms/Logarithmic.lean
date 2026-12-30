import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.TorsionAsForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

theorem cartierFixedIsDlog_holds : CartierFixedIsDlog := by
  intro q k Fb _ _ _ CC hq hk hc hF hC ω hω hfix
  have := hk
  have := hc
  obtain ⟨f, D, hf, hD, he⟩ := (PadicSections.Z.cartier_properties.{0} q).2.2.2.2.2.2.2.2 k Fb hq hF CC hC ω
    (Submodule.subset_span hω) hfix
  refine ⟨f, D, hf, ?_, he⟩
  rw [natCast_zsmul]
  exact hD

end K
end PadicSections
