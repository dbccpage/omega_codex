import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryBasis
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]

theorem nonempty_bd (hp : p ≠ 2) (F : Frame K) : Nonempty (Bd F) := (nonempty_bd₀ hp F).elim (BlockVolumeForm.bd_of_bd₀ hp)

end ArtinSoluble.L.Blk
