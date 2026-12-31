import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.ResolventDegree
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.RootExtraction

namespace PadicSections
namespace G

theorem tame_inertia_detected_by_kummer_roots (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) [Fact r.Prime] : TameInertiaDetection p ka E A r :=
  tameInertiaDetection_of_degreeBound_of_rootExtraction resolventDegreeBound_holds exists_valuation_pow_mul_zpow_eq_one p ka E A r

end G
end PadicSections
