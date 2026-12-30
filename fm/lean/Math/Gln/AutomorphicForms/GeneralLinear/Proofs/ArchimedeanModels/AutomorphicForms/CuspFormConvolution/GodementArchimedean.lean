import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound

namespace GeneralLinearForms.Proofs₂.GodementArchimedean
open GeneralLinearForms.ArchimedeanModels

theorem main : InfiniteKernelAsAdelicConvolution → GodementBoundForAdelicKernels → GodementBoundForKernelsAtInfinity := by
  intro brg godC k _ _ _ _ 𝕜 _ _ _ μ ι _ A n M u ρ hμ hn
  obtain ⟨Kc, hK, hb⟩ := brg k 𝕜 μ ι A n M ρ hμ
  obtain ⟨N₀, hg⟩ := godC k n M u Kc hn hK
  refine ⟨N₀, fun F hF => ?_⟩
  obtain ⟨α, c, hα, he⟩ := hb N₀ F hF
  obtain ⟨C, hC⟩ := hg α hα
  refine ⟨‖c‖ * C, fun φ hφ g => ?_⟩
  rw [he φ hφ.2.1, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC φ hφ g) (norm_nonneg c)

end GeneralLinearForms.Proofs₂.GodementArchimedean
