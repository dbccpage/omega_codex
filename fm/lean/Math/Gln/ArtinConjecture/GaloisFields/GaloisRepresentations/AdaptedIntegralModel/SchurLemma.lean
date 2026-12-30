import Mathlib
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section schur
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} [NeZero n] {Γ : Type} [Group Γ]

theorem schur (H : Subgroup Γ) (r : Γ → GL (Fin n) K)
    (hI : ∀ V : Submodule K (Fin n → K), (∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ h ∈ H, M * (r h).val = (r h).val * M) :
    ∃ a : K, M = a • (1 : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨a, ?_⟩
  let V : Submodule K (Fin n → K) := LinearMap.ker (Matrix.toLin' (M - a • 1))
  have hV : ∀ v, v ∈ V ↔ (M - a • 1) *ᵥ v = 0 := fun v => by
    show Matrix.toLin' (M - a • 1) v = 0 ↔ _
    rw [Matrix.toLin'_apply]
  have inv : ∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V := by
    intro h hh v hv
    rw [hV] at hv ⊢
    have e : (M - a • 1) * (r h).val = (r h).val * (M - a • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hM h hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hI V inv with h | h
  · exfalso
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have h1 : v ∈ V := by
      rw [hV, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have := hv.apply_eq_smul
      rw [Matrix.toLin'_apply] at this
      rw [this, sub_self]
    rw [h, Submodule.mem_bot] at h1
    exact hv.2 h1
  · rw [← sub_eq_zero]
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have : v ∈ V := h ▸ Submodule.mem_top
    rw [hV] at this
    rw [map_zero, LinearMap.zero_apply, Matrix.toLin'_apply]
    exact this
end schur
end ArtinGaloisProofs.SchurConjugationElimination
