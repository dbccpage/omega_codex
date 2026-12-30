import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.RankOne

namespace ArthurParameters

open Classical in
theorem theoremA_of_higher_rank (h : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n),
    (∀ i, ∃ j ≠ i, C.A i j ≠ 0) → G.Arthur) : ArthurRamanujanSplitReductive := fun _ _ _ _ _ _ C =>
  ⟨Chevalley.arthur_of_higher_rank h, fun _ _ _ _ => Split.arthur_of_cover C.standard (Chevalley.arthur_of_higher_rank h _)⟩

end ArthurParameters
