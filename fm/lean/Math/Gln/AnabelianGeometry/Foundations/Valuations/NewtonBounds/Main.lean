import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.NormReduction
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.NewtonNorm
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.TargetNorm
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Part02

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

theorem endN_holds (K : Type) [NormedField K] [IsUltrametricDist K] : EndN K :=
  endN_of K (newtonN2_holds (K := K)) (targetN_holds (K := K)) (finalN_holds (K := K))

end NewtonIdentityNorm
end G
end PadicSections
