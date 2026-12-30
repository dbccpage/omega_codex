import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.FiniteCovers.Diffusion.Defs

namespace FiniteCoverTheory.Statement
open GaussianFoundations GaussianFoundations.Integers

structure Undiffused {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) : Prop where
  crosses : c.square.energy.Crosses c.κTotal
  zeros : ∃ S : Zeros.Spectrum Z, S.Gives c.square.energy ∧ S.Integral
  explicit {S : Zeros.Spectrum Z} : S.Gives c.square.energy → Diffusion.Explicit S c.κTotal

structure NoCoverHasDiffusion : Prop where
  out {L L' : Lin} [World L] [Integers.Large L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z : Flow} [Linear Z] {N : Cover Θ Z}
    (R : Realisation N L') : Undiffused R.curve
  every {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ (Z' : Flow) (_ : Linear Z') (N' : Cover Θ Z'),
    N'.field = N.field ∧ ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L'), Nonempty (Realisation N' L')

end FiniteCoverTheory.Statement
