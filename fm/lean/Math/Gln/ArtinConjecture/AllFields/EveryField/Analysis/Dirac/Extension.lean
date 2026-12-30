import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.BoundedSets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.Approximation
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p : ℕ} (N : ℕ) [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)

theorem isDirac : IsDirac F s (dirac N F s) := Classical.epsilon_spec (Dir.exists_dirac N F s)

end ArtinAllFields.EF.An
