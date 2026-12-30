import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.OperatorAtIdentity
set_option autoImplicit false
open Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def UnitaryZariskiDense : Prop := ∀ (N d : ℕ) (w : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ), IsHighestWeightRep₂ w ξ' →
  ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ u : GL (Fin N) ℂ, u.val * u.valᴴ = 1 → ξ' u * M = M * ξ' u) →
  ∀ g : GL (Fin N) ℂ, ξ' g * M = M * ξ' g

theorem schur_alg {N d : ℕ} (w : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (hw : IsHighestWeightRep₂ w ξ')
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ g, ξ' g * M = M * ξ' g) : ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨-, hirr, v, hv, -⟩ := hw
  have : Nontrivial (Fin d → ℂ) := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨c, ?_⟩
  have hW : (∀ g, ∀ x ∈ Module.End.eigenspace (Matrix.toLin' M) c, ξ' g *ᵥ x ∈ Module.End.eigenspace (Matrix.toLin' M) c) := by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    simp only [Matrix.toLin'_apply] at hx ⊢
    rw [mulVec_mulVec, ← hM g, ← mulVec_mulVec, hx, mulVec_smul]
  rcases hirr _ hW with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 hc)
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hx : x ∈ Module.End.eigenspace (Matrix.toLin' M) c := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [hx, Matrix.toLin'_apply, smul_mulVec, one_mulVec]

theorem schurU_of (hZ : UnitaryZariskiDense) : SchurU := by
  intro N d w ξ' hw M hM
  exact schur_alg w ξ' hw M (hZ N d w ξ' hw M hM)

end ArtinGaloisProofs.GindikinIntegralSplit
