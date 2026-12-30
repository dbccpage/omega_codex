import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.GeometricSide
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.CharacterTraces.IwahoriTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SupercuspidalComponent
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.RestrictedProduct
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.TwistedExpansion
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.InvariantDistribution
import Gln.Functoriality.SmallRank.LFunctions.StrongMultiplicityOne.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankIsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.UnitaryTraceIdentity
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.LimitRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
namespace UnitaryTraceFormula
theorem conjugatePlaceComponent_of_local (h : UnitOrbitalIntegralBasics) : ConjugatePlaceComponent := conjugatePlaceReduction_holds (in0 h) localTraceProperties_holds CyclicBaseChange.Top.inn.glob
theorem fs (h : UnitOrbitalIntegralBasics) : SupercuspidalCongruences := fS (in0 h) hL0 localTraceProperties_holds gPK cAR
theorem gp (h : UnitOrbitalIntegralBasics) : EulerPoincareTraceIsTrace₂ := gP (in0 h) gLU cOC
namespace DefiniteGroupConsequences
variable (h : UnitOrbitalIntegralBasics) (f : UnitaryFundamentalLemma) (c : RationalClassesInAdelicClass) (s : TwistedSpectralExpansion)
include h f c s
theorem in1 : SpectralInputs := ⟨in0 h, hL0, transfer_properties, sEP, bOX, hCT, euler, localTraceProperties_holds, iND, pOS, fR0, gPK, gD, mu, unitaryEllipticCount_of_orbitalBasics h c, trans h f,
  hPK (in0 h) hL0 localTraceProperties_holds CyclicBaseChange.Top.inn.smo CyclicBaseChange.Top.inn.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 s, sYS (in0 h) hL0 sEP (twistedEllipticCount_of_orbitalBasics h), strongMultiplicityOneSplit_holds₄, twistAux₂,
  CyclicBaseChange.Top.inn.glob, SimpleTraceFormula.supercuspidalCoefficients_holds⟩
theorem key : Key := kEY (in1 h f c s)
theorem up : Up := uP (in1 h f c s) (key h f c s)
theorem down : Down := descentOfInputs_holds (in1 h f c s) (key h f c s) (up h f c s) (seed (in0 h))
theorem ev2 : EvenRankOccurrence := eV2 (conjugatePlaceComponent_of_local h) (in1 h f c s) (key h f c s) (up h f c s) (down h f c s) fRM (gp h)
theorem galois_dual_and_conj : GaloisRepresentationsOfDefiniteForms ∧ GaloisRepresentationsOfCuspForms :=
  galoisDefiniteReduction_of_conjugatePlaceComponent (conjugatePlaceComponent_of_local h) (in1 h f c s) (up h f c s) (down h f c s) (ev2 h f c s) (fs h) galoisLimitsAndTwists_holds galoisOddRankSupercuspidal_holds₃ galoisAlgebraicCharacter_holds mU2 eXC
theorem galW : WeakGaloisRepresentationsOfCuspForms := galW_of (galois_dual_and_conj h f c s).2
theorem galoisTotallyRealSelfDual_definite : GaloisTotallyRealSelfDual := galoisTotallyRealSelfDual_reduction (galois_dual_and_conj h f c s).2
theorem upIrr : UpIrr := ascentIrreducibleReduction_of_conjugatePlaceComponent (conjugatePlaceComponent_of_local h) (in1 h f c s) (up h f c s) (mem strongMultiplicityOneSplit_holds₄) (galW h f c s) galoisAlgebraicCharacter_holds galoisLimitsAndTwists_holds
theorem galoisPrincipalSeriesSplit_definite : GaloisPrincipalSeriesSplit := galoisPrincipalSeriesSplit_reduction (galW h f c s)
theorem galDall : GaloisDefiniteAllForms := galoisDefiniteAllReduction_holds (in1 h f c s) (conjugatePlaceComponent_of_local h) (up h f c s) (fs h) (galW h f c s)
end DefiniteGroupConsequences
end UnitaryTraceFormula
