import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.BoundaryVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime]

def IsForm (K : PField p) [FiniteDimensional ℚ_[p] K] (b : ℂ_[p] → ℂ_[p]) : Prop :=
  (∀ z, b z ∈ CritCl.NormalClosureCoefficientField K) ∧ (∀ z z', b (z + z') = b z + b z') ∧ (∀ a ∈ CritCl.NormalClosureCoefficientField K, ∀ z, b (a * z) = a * b z) ∧
    ∀ z, ‖b z‖ ≤ ‖z‖

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
