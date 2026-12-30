import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


section Tens
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Surjective φ) {M : Type} [AddCommGroup M] [Module A M]
include hφ

theorem tmul_eq_zero (m : M) (h : letI := φ.toAlgebra; (1 : B) ⊗ₜ[A] m = 0) : m ∈ RingHom.ker φ • (⊤ : Submodule A M) := by
  let _ := φ.toAlgebra
  let s := Function.surjInv hφ
  have hs (b : B) : φ (s b) = b := Function.surjInv_eq hφ b
  let N := RingHom.ker φ • (⊤ : Submodule A M)
  have key (a : A) (ha : φ a = 0) (m : M) : N.mkQ (a • m) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (by simpa [RingHom.mem_ker] using ha) trivial
  let β : B →ₗ[A] M →ₗ[A] M ⧸ N := LinearMap.mk₂ A (fun b m => N.mkQ (s b • m))
    (fun b₁ b₂ m => by
      rw [← map_add, ← add_smul, ← sub_eq_zero, ← map_sub, ← sub_smul]
      exact key _ (by simp [hs]) m)
    (fun a b m => by
      rw [← map_smul, smul_smul, ← sub_eq_zero, ← map_sub, ← sub_smul]
      exact key _ (by simp [hs, Algebra.smul_def, RingHom.algebraMap_toAlgebra]) m)
    (fun b m₁ m₂ => by simp [smul_add])
    (fun a b m => by rw [smul_comm, map_smul])
  have e : TensorProduct.lift β ((1 : B) ⊗ₜ[A] m) = N.mkQ m := by
    rw [TensorProduct.lift.tmul]
    change N.mkQ (s 1 • m) = N.mkQ m
    rw [← sub_eq_zero, ← map_sub, show s 1 • m - m = (s 1 - 1) • m by rw [sub_smul, one_smul]]
    exact key _ (by simp [hs]) m
  rw [h, map_zero] at e
  exact (Submodule.Quotient.mk_eq_zero N).1 e.symm

end Tens


end ArtinAllFieldsProofs.FiniteSlopeHomology
