import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.InducedVectors
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.SolubleInduction
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.PrimeDegreeStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

def St_hI1 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], Module.finrank F k = 1 → WeakTransferTowers.HasWeakInductions F k

end GeneralLinearForms.SphericalVectors
