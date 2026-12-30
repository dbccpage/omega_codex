import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.TotalComplexFiltration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_total_of_E2 {R : Type} [CommRing R] [IsNoetherianRing R]
    (D : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (fin : ∀ a b : ℕ, Module.Finite R (E2 D a b)) (n : ℕ) :
    Module.Finite R ((D.total (ComplexShape.down ℕ)).homology n) :=
  HochschildSerreTotalComplex.finite_total D fin n

end ArtinAllFieldsProofs.NeatLevelResolution
