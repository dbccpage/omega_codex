import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.Transitivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.LocalSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.Vanishing

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial
noncomputable section

theorem ps_ps : PrimitiveElementGivesCovering := by
  intro R _ _ G _ _ ρ x y F Δ D h hD
  have := h.dom
  have hΔ : ∀ u : ℂ, u ∉ D → Δ.eval u ≠ 0 := fun u hu h0 => hu (hD u h0)
  exact
    { fix := h.fix
      int := h.int
      ex := fun u hu => ps_ex h u (hΔ u hu)
      trans := fun P Q hPQ hP => ps_trans h P Q hPQ (hΔ _ hP)
      loc := fun P hP => ps_loc h P (hΔ _ hP)
      red := fun f hf => ps_red x h.int f hf }

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
