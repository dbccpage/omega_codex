import Gln.AutomorphicForms.GeneralLinear.RankinSelbergDefinitions.Defs
open RamanujanSelberg MeasureTheory
namespace GeneralLinearForms.MultOne
open GeneralLinearForms.RankinSelbergDefinitions
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}
scoped instance (priority := high) lcG : LocallyCompactSpace (G k n) := inferInstance
scoped instance (priority := high) scG : SecondCountableTopology (G k n) := inferInstance
scoped instance (priority := high) t2G : T2Space (G k n) := inferInstance
scoped instance (priority := high) sgG : SigmaCompactSpace (G k n) := inferInstance
scoped instance (priority := high) fcG : FirstCountableTopology (G k n) := inferInstance
scoped instance (priority := high) omG : OpensMeasurableSpace (G k n) := inferInstance
scoped instance (priority := high) mmG : MeasurableMul₂ (G k n) := inferInstance
scoped instance (priority := high) measurableMulGeneralLinear : MeasurableMul (G k n) := inferInstance
scoped instance (priority := high) miG : MeasurableInv (G k n) := inferInstance
scoped instance (priority := high) sfG : SigmaFinite (Measure.haar : Measure (G k n)) := inferInstance
scoped instance (priority := high) bQ : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
end GeneralLinearForms.MultOne
