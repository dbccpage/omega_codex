import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.GeometricSubgroup

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums FunctionFieldLFunctionRoots MarkedLineTower₂ Classical

def HuI : Prop := ∀ (k F L : Type) [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] (g g' : ℕ), IsAlgClosed k → IsFunField k F → IsGenus k F g → IsGenus k L g' →
  (Module.finrank F L : ℤ) * (2 * g - 2) ≤ 2 * g' - 2

def HurwitzImplicationReduction : Prop := HuI → HurwitzOfKummerLayers

end TowerRegulators
end G
end PadicSections
