import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.UnramifiedTwistCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem exists_twists (s : Bool) : ∃ θ : ℕ → Chars Kˣ ℂ_[p], Chars.Affinoid (Set.range θ) ∧ (∀ m, IsAlg (θ m)) ∧
    (∀ m, ∀ σ ∈ cmType K s, integerWeights (θ m) σ = 0) ∧ (∀ B : Emb p K → ℤ, ∀ᶠ m in atTop, ∀ σ ∈ cmType K (!s), B σ ≤ integerWeights (θ m) σ) ∧
    ∀ u : Kˣ, ‖(u : K)‖ = 1 → Tendsto (fun m => (θ m u : ℂ_[p])) atTop (𝓝 1) :=
  UnramifiedTwistFamily.exists_twists_aux s

end ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
