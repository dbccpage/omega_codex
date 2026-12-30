import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.StableFiniteSets
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.UltrafilterLimit

namespace PadicSections
namespace G

theorem killedElementInInertia_holds : KilledElementInInertia := by
  intro p ka E A _ _ _ _ _ hS r hr _ x _ h1 hpr hK
  exact exists_isInertiaElement_of_agree_on_finsets x h1 (exists_inertia_agree_on_finset p hS.2.2.2.2.isAlgebraic hr hpr hK)

end G
end PadicSections
