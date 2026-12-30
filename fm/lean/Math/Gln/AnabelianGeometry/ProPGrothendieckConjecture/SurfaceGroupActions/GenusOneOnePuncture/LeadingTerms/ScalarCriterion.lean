import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes

namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
theorem markedSubgroupExists_of_independentFormsCriterion (le : LineCharactersExist) (np : NP) (ct : IndependentFormsCriterion) : MarkedSubgroupExists := fun p _ Y M =>
  let ⟨⟨L⟩, V, v, _⟩ := le p Y M (0 : Fin 1)
  ⟨V, v, ct p Y M _ L V v (np p Y M _ L)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
