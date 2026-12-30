import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.QuadraticSymbol
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors
import Gln.AutomorphicForms.GeneralLinear.UniformDecay.Statement
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.TowerStatements
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.TowerSystems

def St_hLI : Prop := PrimeInduction → PrimeBaseChange → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Reach F → (Module.finrank F E).Prime → HasL F E ∧ HasWeakInductions F E

end GeneralLinearForms.WeakTransferTowers
