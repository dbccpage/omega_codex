import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Main
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.ChevalleyWeil
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Join
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Lifting
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Motive
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Orbit
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Primes
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Rigid
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Separation
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Specialise
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.TraceTransfer
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Untwisting

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym

theorem finiteRamification_of (density : Step.Density) (chebotarev : Step.Chebotarev)
    (abelian : Step.AbelianOfWeil) (jacobian : Reduction.ClassGroupLocal)
    (rational : Motives.RationalCombination) (semisimple : ProPGrothendieck.FW.F1) (tate : ProPGrothendieck.FW.F2) :
    FiniteRamification :=
  have good := Reduction.localGoodReduction jacobian
  finiteRamification_of_steps
    (primesExist_of layersExist density chebotarev (Reduction.goodReduction jacobian)) oneOrbit
    (motivicOfRamification density chebotarev abelian good rational semisimple tate)
    (rigidOfTails cyclicRigidity chevalleyWeil) specialisation untwisting
    (traceTransfer density chebotarev good) separation

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
