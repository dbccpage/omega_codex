import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.OneDegree
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open CategoryTheory

variable {R : Type} [CommRing R] {k : Type} [Field k] {x : R →+* k}

theorem small_hom {M N : ModuleCat.{0} R} {g : M ⟶ N} (hg : g ∈ RingHom.ker x • (⊤ : Submodule R (M ⟶ N))) : Small x g.hom := by
  refine Submodule.smul_induction_on hg (fun m hm f _ => ?_) (fun f₁ f₂ h₁ h₂ => ?_)
  · rw [ModuleCat.hom_smul]; exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [ModuleCat.hom_add]; exact Submodule.add_mem _ h₁ h₂

variable (Y : CochainComplex (ModuleCat.{0} R) ℤ)

theorem rankAt_data {i : ℤ} {r : ℕ} (hr : ArtinAllFields.OperatorCalculus.RankAt x (𝟙 Y) i r) (i₀ i₁ : ℤ) (h0 : i₀ + 1 = i) (h1 : i + 1 = i₁) :
    ∃ (h : R) (a : Y.X i →ₗ[R] Y.X i₀) (b : Y.X i₁ →ₗ[R] Y.X i) (s : Y.X i →ₗ[R] (Fin r → R)) (t : (Fin r → R) →ₗ[R] Y.X i),
      x h ≠ 0 ∧ Small x (t ∘ₗ s - h • LinearMap.id + (Y.d i₀ i).hom ∘ₗ a + b ∘ₗ (Y.d i i₁).hom) := by
  obtain rfl : i₀ = i - 1 := by omega
  obtain rfl : i₁ = i + 1 := by omega
  obtain ⟨h, hu, a, b, s, t, hm⟩ := hr
  refine ⟨h, a.hom, b.hom, s.hom, t.hom, hu.ne_zero, ?_⟩
  have := (small_hom hm).smul (-1)
  refine Small.of_eq ?_ this
  simp only [HomologicalComplex.id_f, ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_comp, ModuleCat.hom_id]
  module

end ArtinAllFieldsProofs.StageRingChange
