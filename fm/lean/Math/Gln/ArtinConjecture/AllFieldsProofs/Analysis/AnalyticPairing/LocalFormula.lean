import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IndicatorFunction
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.MahlerCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalGluing
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.VariableSwap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem loc (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∃ r, StdOver F S s 𝔉 j r ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∃ u : ℤ → ℂ_[p]ˣ, StdValue F S s 𝔉 j y u := by
  cases s with
  | true => exact glue_true F hS 𝔉
  | false => exact swap F hS 𝔉 fun 𝔉' => glue_true F hS 𝔉'

end ArtinAllFieldsProofs.AnalyticPairing
