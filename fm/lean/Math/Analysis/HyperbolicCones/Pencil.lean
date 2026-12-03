import Analysis.HyperbolicCones.PencilRepresentation
import Analysis.HyperbolicCones.PencilSplit
import Analysis.HyperbolicCones.PencilRecovery
import Analysis.HyperbolicCones.PencilRegularization
import Analysis.HyperbolicCones.ConeInterior
import Analysis.HyperbolicCones.ConeZero

namespace OAI

noncomputable section

namespace Paper256

theorem pencil_normalization (N : ℕ) (_hN : 0 < N) (L : Ambient →ₗ[ℝ] Sym N)
    (hL : cone = {x | (L x : Mat N ℝ).PosSemidef}) : Nonempty NormalizedPencil := by
  obtain ⟨m, hm, C, hC, hrep⟩ := representation_compression_of_zero_slice cone L hL
    basePoint_mem_interior_cone cone_zero_slice
  obtain ⟨P⟩ := blockPencil_exists cone m hm C hC hrep cone_zero_slice
  exact P.normalized_exists cone_positive_slice

end Paper256

end

end OAI
