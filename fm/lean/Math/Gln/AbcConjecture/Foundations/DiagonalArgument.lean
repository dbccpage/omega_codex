module

public import Gln.AbcConjecture.Foundations.DiagonalArgument.Main
public import Gln.AbcConjecture.Foundations.Spectral.RatedClass

@[expose] public section

namespace AbcFoundations.Diagonal

theorem noRingIdentity : NoRingIdentity :=
  Classical.byContradiction fun h => diagonal (Spectral.ratedCrossingExpansion_of h) (Spectral.ratedCayleyRouting_of h)

end AbcFoundations.Diagonal
