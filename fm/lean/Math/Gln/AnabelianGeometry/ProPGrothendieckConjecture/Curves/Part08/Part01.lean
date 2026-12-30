import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part02

namespace ProPGrothendieck.CurveTowers.N
theorem j0_holds : J0 := by
  intro p _ F _ _ _ L C π d m cc V _ _ ι g nw Y θ τ η hY hθ sy
  have := finrank_eq_and_adjoin_range_eq_top p F L C π d m cc V ι g nw Y θ τ ((τ d).eigenspace θ) ((τ d).eigenspace θ).subtype η Subtype.val_injective (Submodule.range_subtype _) hY hθ sy
  exact this
end ProPGrothendieck.CurveTowers.N
