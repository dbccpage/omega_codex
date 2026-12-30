import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.Main
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.Main

namespace PadicSections
namespace G

theorem galoisInertiaProperties_of_powerRelationKilled (hK : PowerRelationKilledByUnramified) (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A]
    [Algebra E A] [Algebra ka E] : GaloisInertiaProperties p ka E A where
  n1 := fun r hr hS hrp => @inertiaOfPowerRelation_of_inertia_of_characters killedElementInInertia_holds hK p ka E A _ _ _ _ _ hS r hr hrp
  n2 := fun r hr hS hrp => proPrime_fixes_at_most_one_place p ka E A hS r hr hrp
  n3 := fun hS => closure_aut_torsion_free p ka E A hS
  n4 := fun r hr hS hrp => @tame_generator_and_frattini_decomposition p ka E A _ _ _ _ _ hS r hr hrp

theorem tameGeneratorOverFunctionField_holds₂ : TameGeneratorOverFunctionField := tameGeneratorOverFunctionField_holds

end G
end PadicSections
