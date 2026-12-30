import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.HahnBanachZorn
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem hahnBanach_extension {r : ℕ} (e β : Fin r → ℂ_[p]) (hβ : ∀ j, β j ∈ CritCl.NormalClosureCoefficientField K)
    (le : ∀ d : Fin r → ℂ_[p], (∀ j, d j ∈ CritCl.NormalClosureCoefficientField K) → ‖∑ j, d j * β j‖ ≤ ‖∑ j, d j * e j‖) :
    ∃ b, IsForm K b ∧ ∀ j, b (e j) = β j := hahnBanach_ingleton K e β hβ le

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
