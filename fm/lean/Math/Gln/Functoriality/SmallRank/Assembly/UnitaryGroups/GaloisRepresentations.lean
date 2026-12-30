import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.DefiniteGroup
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.HermitianSpaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.SignPatterns
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
namespace UnitaryTraceFormula
theorem localInputs : LocalInputs₃ := in0 unitOrbitalIntegralBasics_holds
theorem unitaryEllipticCount : UnitaryEllipticCount₂ := unitaryEllipticCount_of_orbitalBasics unitOrbitalIntegralBasics_holds rationalClassesInAdelicClass_holds
theorem twistedEllipticCount : TwistedEllipticCount₂ := twistedEllipticCount_of_orbitalBasics unitOrbitalIntegralBasics_holds
theorem trans' : Trans := trans unitOrbitalIntegralBasics_holds fl
theorem locc' : ConjugatePlaceComponent := conjugatePlaceComponent_of_local unitOrbitalIntegralBasics_holds
theorem fs' : SupercuspidalCongruences := fs unitOrbitalIntegralBasics_holds
theorem gp' : EulerPoincareTraceIsTrace₂ := gp unitOrbitalIntegralBasics_holds
theorem seed' : Seed := seed localInputs
namespace SpectralExpansionConsequences
variable (s : TwistedSpectralExpansion)
include s
theorem in1 : SpectralInputs := DefiniteGroupConsequences.in1 unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem key : Key := DefiniteGroupConsequences.key unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem up : Up := DefiniteGroupConsequences.up unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem down : Down := DefiniteGroupConsequences.down unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem ev2 : EvenRankOccurrence := DefiniteGroupConsequences.ev2 unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galD : GaloisRepresentationsOfDefiniteForms := (DefiniteGroupConsequences.galois_dual_and_conj unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s).1
theorem galC : GaloisRepresentationsOfCuspForms := (DefiniteGroupConsequences.galois_dual_and_conj unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s).2
theorem galW : WeakGaloisRepresentationsOfCuspForms := DefiniteGroupConsequences.galW unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galoisTotallyRealSelfDual₂ : GaloisTotallyRealSelfDual := DefiniteGroupConsequences.galoisTotallyRealSelfDual_definite unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem upIrr : UpIrr := DefiniteGroupConsequences.upIrr unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galoisPrincipalSeriesSplit₂ : GaloisPrincipalSeriesSplit := DefiniteGroupConsequences.galoisPrincipalSeriesSplit_definite unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galDall : GaloisDefiniteAllForms := DefiniteGroupConsequences.galDall unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galWeak : GalWeak := galWeak_of (galW s)
theorem galWeakB : ConjSelfDualGaloisRep.GalWeak := galWeakB_of (galW s)
theorem galWeakTR : GaloisRepSelfDualTotallyReal := galWeakTR_of (galoisTotallyRealSelfDual₂ s)
end SpectralExpansionConsequences
end UnitaryTraceFormula
