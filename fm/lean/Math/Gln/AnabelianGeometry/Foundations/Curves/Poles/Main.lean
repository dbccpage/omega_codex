import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Combination
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Part02
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PolynomialRelation

namespace PadicSections
namespace G
namespace UltralimitFunctionField

theorem relation_hypothesis_holds (g : ℤ) : HypRel g := relation_hypothesis_of_boundedBivariateRelation plane_relation_exists g

theorem function_field_place_pole_facts (g : ℤ) : HypPlaces g ∧ HypOnePole g ∧ HypPoleBound g ∧ HypPoleCount g ∧
    HypRel g ∧ HypComb g :=
  ⟨places_hypothesis_holds g, onePole_hypothesis_holds g, poleBound_hypothesis_holds g, poleCount_hypothesis_holds g,
    relation_hypothesis_holds g, combination_hypothesis_holds g⟩

end UltralimitFunctionField
end G
end PadicSections
