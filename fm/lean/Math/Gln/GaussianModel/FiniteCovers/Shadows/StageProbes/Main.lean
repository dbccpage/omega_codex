import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.Subsequence

namespace FiniteCoverTheory.Shadows
open GaussianFoundations Filter

theorem exists_remote {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) :
    ∃ (L₁ L₂ : Lin) (_ : World L₁) (_ : World L₂) (_ : Sheaves L₂) (_ : Places L₂), Nonempty (Remote L₁ L₂ S) := by
  have := S.ground.large
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨δ, k, -, diag⟩ := Λ.exists_ext
  obtain ⟨L₂, _, e, k', large⟩ := GaussianFoundations.Large.exists_large (δ.weak.primes S.Θ.primes) (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨M, big⟩ := LanglandsGroupTheory.exists_enlarges S.E.toCover (k'.comp k).slopes
  exact ⟨L₁, L₂, _, _, inferInstance, inferInstance, ⟨_, Λ, e, k'.slopes, large, _, Low.closure_of M (big.isAbsolute (k'.comp k).slopes S.absolute),
    Low.exists_subseq_probe_isLimit ⟨k, diag⟩ e big⟩⟩

end FiniteCoverTheory.Shadows
