import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.DualBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open Matrix
open LocalCorrespondence (lf WD)

theorem gd_of_eigenvalue_norm_bounds {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (Φ : x.W) {θ : ℝ} (hN : V.N = 0)
    (hb : ∀ (μ : ℂ) (a : Fin n → ℂ), a ≠ 0 → V.ρ Φ *ᵥ a = μ • a →
      (x.q : ℝ) ^ (-θ) ≤ ‖μ‖ ∧ ‖μ‖ ≤ (x.q : ℝ) ^ θ) : ArtinGaloisProofs.a12_ht.Gd Φ θ V := by
  let S : Set (Fin n → ℂ) := {a | ∃ μ : ℂ, V.ρ Φ *ᵥ a = μ • a ∧ (x.q : ℝ) ^ (-θ) ≤ ‖μ‖ ∧ ‖μ‖ ≤ (x.q : ℝ) ^ θ}
  refine ArtinGaloisProofs.a12_ht.Gd.intro (S := S) 0 0 ?_ (fun a _ => by simp [hN]) (fun a _ => by simp [hN])
    (fun a _ => by simp) fun a ha => ?_
  · rw [eq_top_iff, ← (V.ss Φ).iSup_eigenspace_eq_top]
    refine iSup_le fun μ y hy => ?_
    rw [Module.End.mem_eigenspace_iff] at hy
    by_cases h0 : y = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨μ, hy, hb μ y h0 hy⟩
  · obtain ⟨μ, he, h1, h2⟩ := ha
    refine ⟨μ, 0, he, by simp, ?_, ?_⟩
    · simpa using h1
    · simpa using h2

end ArtinGaloisProofs.entLocA
