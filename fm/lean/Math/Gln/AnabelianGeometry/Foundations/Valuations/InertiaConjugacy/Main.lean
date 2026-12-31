import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.KummerExponent
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FromTameDetection
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.Main
import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.Compactness
import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.WildIsProP

namespace PadicSections
namespace G

theorem proInertiaConjugacyOfFunctionField_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) [Fact r.Prime] : ProInertiaConjugacyOfFunctionField p ka E A r :=
  proInertiaConjugacyOfFunctionField_of_wild_compactness r (inertiaKummerExponent_holds p ka E A r) (wildConjugacyOnFinsets_of_tameInertiaDetection r (tame_inertia_detected_by_kummer_roots p ka E A r))
    (wildInertiaCompactness_holds p ka E A) (wildInertiaIsProP_holds p ka E A)

end G
end PadicSections
