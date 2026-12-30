import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.BasePointFreeQuotient
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.QuotientDescent

namespace PadicSections.G.ThetaVarieties

theorem rationalDivisorDifference_holds : Rb := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hmd L D₁ D₂ n h hh hb hU
  have hLD := placeDivisorFirstStatement_holds p K k Ω hp hUm C hmd L
  have hLA : ∀ c ∈ L, algebraMap Ω C.F c ∈ C.FunctionSubfieldOver L := fun c hc =>
    Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  obtain ⟨i₀, hi⟩ := hb C.inf
  have hi₀ : h i₀ ≠ 0 := by
    intro e
    apply hi
    rw [e]
    exact Submodule.zero_mem _
  exact PadicSections.G.MultiplierSubspaceDescent.descent L (C.FunctionSubfieldOver L) hLA (fun π m a x hx h0 => hLD π m a x hx h0)
    (B.LSp D₁) (B.LSp (D₁ - D₂)) hU h (fun i => (hh i).1) i₀ hi₀
    (PadicSections.G.DiscreteValuationCharacterization.char (fun i => (hh i).2) hb)

end PadicSections.G.ThetaVarieties
