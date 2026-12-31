import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
def EtaGr2 : Prop := ForallSetups fun _ _ _ _ X => ∀ n, ∃ M : ℕ, ∀ k : ℕ, ∀ dual (η : X.ValuedDifferentialForm n), X.Closed dual η → ∀ a, ∃ C : ℝ,
  ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ k (η · a) x‖ ≤ C * X.sz x ^ (M + k)
def HomotopyFormulaOfDerivativeGrowth : Prop := DifferentialFormLemmas → EtaGr2 → GamInt → S3b
end ArtinGalois.Z
