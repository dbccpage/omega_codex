import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.MahlerDivisibilityNormBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)

theorem mahler_nrm (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ)
    (D : Emb p K → ℤ) (n : Vec.Two N F →₀ ℕ),
    ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => ext0 (fun x => monom m D (a * x⁻¹ * b) * algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x))
      (Vec.latPt (𝔉.b j) k)) n‖ ≤ (p : ℝ)⁻¹ ^ n.degree := SmallNrm.mahler F 𝔉

end ArtinAllFieldsProofs.AnalyticPairing
