import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpKernels

open scoped Classical

namespace GeneralLinearForms.Proofs₂.GodementProduct
open GeneralLinearForms.ArchimedeanModels

theorem main : BumpIsDifferentiableKernel → GodementBoundForComplexKernels → GodementBoundForBumps := by
  intro kjc god3 k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hU β hβ
  have hρ : ∃ ρ : ℝ, ∀ i, ∀ N : ℕ, IsCompactlySupportedContDiffKernel N ρ fun x : GL (Fin f.n) 𝕜 => (β i x.val : ℂ) := by
    choose r hr using fun i => kjc 𝕜 f.n (β i) (hβ i)
    refine ⟨∑ i, |r i|, fun i N => hr i _ ?_ N⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |r i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨ρ, hρ⟩ := hρ
  obtain ⟨N₀, hN⟩ := god3 k 𝕜 μ ι A f M 𝒰 ρ hμ hU
  exact hN (fun i x => (β i x.val : ℂ)) fun i => hρ i N₀

end GeneralLinearForms.Proofs₂.GodementProduct
