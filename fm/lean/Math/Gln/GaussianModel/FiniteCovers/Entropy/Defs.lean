import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.Bounds

namespace FiniteCoverTheory.Entropy
open GaussianFoundations

theorem Gauss.countable_sites {L : Lin} [World L] {C : Constants L} (G : Gauss C) : G.sites.Countable := Set.countable_range _

end FiniteCoverTheory.Entropy
