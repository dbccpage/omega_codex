import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.VanishingReduction
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.NonspecialPoints
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_nonspecialPointFamily (hAv : PlaceDivisorSixthStatement) (hRa : PlaceDivisorFifthStatement) : ExistsNonspecialPointFamily := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hUm C hC
  obtain ⟨E, -, hE, hpt, hℓ, -⟩ := PadicSections.G.Mv.RationalPointChoice.pts hp hUm hC Δ hAv hRa
  exact ⟨E, hE, fun j => (hpt j).1, hℓ⟩

end PadicSections.G
