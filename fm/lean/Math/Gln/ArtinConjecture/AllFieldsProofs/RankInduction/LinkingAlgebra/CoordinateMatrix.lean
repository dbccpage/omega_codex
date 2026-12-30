import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplementaryBlockProjection
open Matrix

variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]

def matOf (c : V →ₗ[k] (ι → k)) (β : ι → V) (f : V →ₗ[k] V) : Matrix ι ι k := Matrix.of fun a b => c (f (β b)) a

theorem matOf_mulVec (c : V →ₗ[k] (ι → k)) (β : ι → V) (f : V →ₗ[k] V) (v : ι → k) :
    matOf c β f *ᵥ v = c (f (∑ b, v b • β b)) := by
  funext a
  simp only [matOf, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

theorem mat_ext {M N : Matrix ι ι k} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext a b
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single b 1)) a

theorem c_sum (c : V →ₗ[k] (ι → k)) (β : ι → V) (hδ : ∀ b, c (β b) = Pi.single b 1) (v : ι → k) :
    c (∑ b, v b • β b) = v := by
  funext a
  simp [map_sum, hδ, Finset.sum_apply, Pi.single_apply]

theorem matOf_one (c : V →ₗ[k] (ι → k)) (β : ι → V) (hδ : ∀ b, c (β b) = Pi.single b 1) :
    matOf c β LinearMap.id = 1 := by
  ext a b
  simp [matOf, hδ, Matrix.one_apply, Pi.single_apply]

section Sub
variable (c : V →ₗ[k] (ι → k)) (β : ι → V) (P : Submodule k V) (hβ : ∀ b, β b ∈ P)
  (hδ : ∀ b, c (β b) = Pi.single b 1) (hinj : ∀ q ∈ P, ∀ q' ∈ P, c q = c q' → q = q')
include hβ hδ hinj

theorem recon {q : V} (hq : q ∈ P) : ∑ b, c q b • β b = q :=
  hinj _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hβ b)) _ hq (c_sum c β hδ _)

theorem matOf_mulVec_c (f : V →ₗ[k] V) {q : V} (hq : q ∈ P) : matOf c β f *ᵥ c q = c (f q) := by
  rw [matOf_mulVec, recon c β P hβ hδ hinj hq]

theorem matOf_comp (f g : V →ₗ[k] V) (hg : ∀ q ∈ P, g q ∈ P) :
    matOf c β (f ∘ₗ g) = matOf c β f * matOf c β g := by
  refine mat_ext fun v => ?_
  have hs : ∑ b, v b • β b ∈ P := Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hβ b)
  rw [← Matrix.mulVec_mulVec, matOf_mulVec, matOf_mulVec, matOf_mulVec, recon c β P hβ hδ hinj (hg _ hs)]
  rfl
end Sub

section Quot
variable (c : V →ₗ[k] (ι → k)) (β : ι → V) (hδ : ∀ b, c (β b) = Pi.single b 1)
include hδ

theorem matOf_mulVec_q (f : V →ₗ[k] V) (hf : ∀ q, c q = 0 → c (f q) = 0) (q : V) : matOf c β f *ᵥ c q = c (f q) := by
  rw [matOf_mulVec]
  have h0 : c (q - ∑ b, c q b • β b) = 0 := by rw [map_sub, c_sum c β hδ, sub_self]
  have := hf _ h0
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this.symm

theorem matOf_comp_q (f g : V →ₗ[k] V) (hf : ∀ q, c q = 0 → c (f q) = 0) :
    matOf c β (f ∘ₗ g) = matOf c β f * matOf c β g := by
  refine mat_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, matOf_mulVec c β g, matOf_mulVec_q c β hδ f hf, matOf_mulVec]
  rfl
end Quot

end ArtinAllFieldsProofs.ComplementaryBlockProjection
