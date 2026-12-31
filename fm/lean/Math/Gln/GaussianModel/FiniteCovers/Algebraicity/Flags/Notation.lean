import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.LatticeValuations

namespace FiniteCoverTheory.Flags
open GaussianFoundations

macro "to_found" : tactic => `(tactic| simp -failIfUnchanged only [dist_eq_d2])

end FiniteCoverTheory.Flags
