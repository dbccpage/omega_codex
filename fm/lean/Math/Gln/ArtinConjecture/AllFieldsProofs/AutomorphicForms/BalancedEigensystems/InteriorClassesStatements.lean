import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.SquareIntegrableClasses
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology

def InteriorClassPartExact : Prop := DeRhamInputs → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ g : Glob G Gf, g.SmoothedCuspFormsBounded₃ S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ (X : Type) (t : X → MonoidAlgebra ℂ Gf) (θ : X → ℂ) k c,
    (∀ x, t x ∈ L.hecke) → Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → HasCompactSupportModLattice (latticeImage g) c →
    (∀ x, ∃ b, Form w (latticeImage g) L b ∧ heckeActionForm (t x) c - θ x • c = dExt w b) →
    ∃ ψ, Form w (latticeImage g) L ψ ∧ HasFormDegree k ψ ∧ dExt w ψ = 0 ∧ dCod w ψ = 0 ∧ SqI g ψ ∧ (∀ x, heckeActionForm (t x) ψ = θ x • ψ) ∧
      (∀ V, IsOpen V → (S.K : Set G) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ formSmoothing w g.μG Φ ψ = ψ) ∧
      ∀ c', Form w (latticeImage g) L c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g ψ c' = formInnerProduct g c c'

def HarmonicProjectionCohomologous : Prop := DeRhamInputs → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => ∀ h, HarmonicRepresentatives w g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ (X : Type) (t : X → MonoidAlgebra ℂ Gf) (θ : X → ℂ) k c,
    (∀ x, t x ∈ L.hecke) → Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → HasCompactSupportModLattice (latticeImage g) c →
    (∀ x, ∃ b, Form w (latticeImage g) L b ∧ heckeActionForm (t x) c - θ x • c = dExt w b) →
    ∃ y ψ, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ Form w (latticeImage g) L ψ ∧ HasFormDegree k ψ ∧ dExt w ψ = 0 ∧ dCod w ψ = 0 ∧ SqI g ψ ∧ IsOrthogonalToCuspForms g ψ ∧
      (∀ x, heckeActionForm (t x) ψ = θ x • ψ ∧ M.π.asAlgebraHom (t x) y = θ x • y) ∧
      (∃ Φ, EulerPoincareKernel S g.μG Φ ∧ formSmoothing w g.μG Φ ψ = ψ) ∧
      ∀ c', Form w (latticeImage g) L c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g (h y + ψ) c' = formInnerProduct g c c'

def PTotBOf : Prop := HarmonicProjectionStatements.WeakHarmonicRegularity → InteriorClassPartExact

def ProjBOf : Prop := InteriorClassPartExact → HarmonicProjectionStatements.CuspidalPartHarmonic → HarmonicProjectionCohomologous

end ArtinAllFieldsProofs.P3_11
