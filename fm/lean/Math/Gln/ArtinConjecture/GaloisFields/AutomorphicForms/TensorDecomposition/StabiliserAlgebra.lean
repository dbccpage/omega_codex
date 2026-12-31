import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.FixedVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.p2
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem fix_ne_bot_of_line {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (U : Subgroup (GL (Fin n) x.K))
    (h : Module.finrank ℂ (Fix σ U) = 1) : Fix σ U ≠ ⊥ := by
  intro hb
  rw [hb, finrank_bot] at h
  exact absurd h (by norm_num)

def stabAlg {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (X : Submodule ℂ (⨂[ℂ] i, M i)) (i : ι) : Subalgebra ℂ (Module.End ℂ (M i)) where
  carrier := {T | ∀ y ∈ X, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T) y ∈ X}
  mul_mem' := by
    intro T T' hT hT' y hy
    have : Function.update (fun j => (LinearMap.id : M j →ₗ[ℂ] M j)) i (T * T') =
        fun j => Function.update (fun j => (LinearMap.id : M j →ₗ[ℂ] M j)) i T j ∘ₗ
          Function.update (fun j => (LinearMap.id : M j →ₗ[ℂ] M j)) i T' j := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [Module.End.mul_eq_comp]
      · simp [Function.update_of_ne hj]
    show PiTensorProduct.map _ y ∈ X
    rw [this, PiTensorProduct.map_comp, LinearMap.comp_apply]
    exact hT _ (hT' y hy)
  add_mem' := by
    intro T T' hT hT' y hy
    show PiTensorProduct.map _ y ∈ X
    rw [PiTensorProduct.map_update_add, LinearMap.add_apply]
    exact X.add_mem (hT y hy) (hT' y hy)
  algebraMap_mem' := by
    intro c y hy
    show PiTensorProduct.map _ y ∈ X
    have : (algebraMap ℂ (Module.End ℂ (M i)) c) = c • (LinearMap.id : M i →ₗ[ℂ] M i) := by
      ext v; simp [Algebra.algebraMap_eq_smul_one]
    rw [this, PiTensorProduct.map_update_smul, Function.update_eq_self, PiTensorProduct.map_id]
    exact X.smul_mem c hy

end ArtinGaloisProofs.p2
