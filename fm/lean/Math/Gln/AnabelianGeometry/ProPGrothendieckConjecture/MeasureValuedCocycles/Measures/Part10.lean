import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem extensionPairTheorem_of_extensionPairLemma : ExtensionPairLemma → CommonKernelExtensionLemma → CommonKernelExtensionComparison → ExtensionPairFirstProperty → ExtensionPairComparison → ExtensionPairTheorem := by
  intro hOP hGU hGX hID hGF p _ G P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' l W hW J hl hA h
  obtain ⟨w₀⟩ := hW
  obtain ⟨α, hα⟩ := h w₀
  obtain ⟨M'', hc, H⟩ := hID p G P E P' E' n χ s M M' l (J w₀) α hl hα
  obtain ⟨U, hU, hN, k1, k2⟩ := hOP p G P E P E' n χ s M M'' hA.1
  have e : α.trans α.symm = .refl P := by ext; simp
  have h1 := hGU p G P E E' n χ s M M'' W J w₀ U hc hA hU k1 k2 (fun w => by
    obtain ⟨β, hβ⟩ := h w
    exact ⟨_, (H _ _).1 hβ⟩) (e ▸ (H _ _).1 hα)
  obtain ⟨g, -, hg⟩ := hA.2.1 w₀
  haveI : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have h2 := hGX p G P E E' n χ s M M'' U hc hN ⟨g ^ U.index, U.pow_index_mem g, by
    rw [map_pow, isOfFinOrder_pow]
    rintro (h | h)
    · exact hg h
    · exact U.index_ne_zero_of_finite h⟩ h1
  exact hGF p G P E P' E' n χ s M M' l α ⟨g, hg⟩ ((H _ _).2 (e ▸ h2))
end ProPGrothendieck.MeasureValuedCocycles
