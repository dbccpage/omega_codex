import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.RankOneTensorFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ExtensionOfCoefficients
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

theorem nonempty_vectors (hp : 7 ≤ p) (F : Model 𝔈 K) (𝒱 : Weight N) : Nonempty (Vectors F 𝒱) := by
  obtain ⟨G, _, _, _, E, S, hS⟩ := exists_isUniv K
  obtain ⟨u, hu, h⟩ := exists_scalars hp hS F 𝒱
  exact ⟨CoefficientExtension₂.vectors hS hu fun s => (CoefficientExtension₂.nonempty_base (h s)).some⟩

end ArtinSoluble.L.Vec
