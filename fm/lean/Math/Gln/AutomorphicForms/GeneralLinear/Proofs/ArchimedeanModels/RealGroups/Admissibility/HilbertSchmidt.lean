import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpKernels

open scoped Classical

namespace GeneralLinearForms.Proofs₂.AdmissibilityHilbertSchmidt
open GeneralLinearForms.ArchimedeanModels

theorem main : BumpIsDifferentiableKernel → GodementBoundForKernelsAtInfinity → GodementBoundForBumpProducts := by
  intro kjc godW k _ _ _ _ 𝕜 _ _ _ μ ι _ A n M u β hμ hn hβ
  have hρ : ∃ ρ : ℝ, ∀ i, ∀ N : ℕ, IsCompactlySupportedContDiffKernel N ρ fun x : GL (Fin n) 𝕜 => (β i x.val : ℂ) := by
    choose r hr using fun i => kjc 𝕜 n (β i) (hβ i)
    refine ⟨∑ i, |r i|, fun i N => hr i _ ?_ N⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |r i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨ρ, hρ⟩ := hρ
  obtain ⟨N₀, hN⟩ := godW k 𝕜 μ ι A n M u ρ hμ hn
  exact hN (fun i x => (β i x.val : ℂ)) fun i => hρ i N₀

end GeneralLinearForms.Proofs₂.AdmissibilityHilbertSchmidt
