import Gln.GaussianModel.FiniteCovers.MainStatements
import Gln.GaussianModel.FiniteCovers.Converse.CharactersAtInfinity
import Gln.GaussianModel.FiniteCovers.Converse.Systems.Main

namespace FiniteCoverTheory

instance [FiniteCovers] : FiniteCoverConverse.Converse :=
  ⟨fun inf => Converse.Sides.isAlgebraic inf (Stage.fewCharacters _ inf) (FiniteCovers.out _)⟩

end FiniteCoverTheory
