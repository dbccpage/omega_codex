import Mathlib
noncomputable section
open Polynomial IntermediateField

namespace PadicSections.G.EigenspaceScalarExtension

variable {F L : Type} [Field F] [Field L] [Algebra F L] {n m : ℕ}

theorem rk_range (B : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (LinearMap.range (Matrix.toLin' B)) ≤
      Module.finrank L (LinearMap.range (Matrix.toLin' (B.map (algebraMap F L)))) := by
  set R := LinearMap.range (Matrix.toLin' B)
  set R' := LinearMap.range (Matrix.toLin' (B.map (algebraMap F L)))
  let b := Module.finBasis F R
  have hli : LinearIndependent F (fun j => ((b j : R) : Fin m → F)) :=
    b.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
  have hli' : LinearIndependent L (fun j => algebraMap F L ∘ ((b j : R) : Fin m → F)) :=
    linearIndependent_algebraMap_comp_iff.mpr hli
  have hmem : ∀ j, algebraMap F L ∘ ((b j : R) : Fin m → F) ∈ R' := by
    intro j
    obtain ⟨x, hx⟩ := (b j).2
    refine ⟨algebraMap F L ∘ x, ?_⟩
    rw [← hx]
    funext i
    simp only [Matrix.toLin'_apply, Function.comp_apply]
    exact (RingHom.map_mulVec _ _ _ _).symm
  let w : Fin (Module.finrank F R) → R' := fun j => ⟨_, hmem j⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp R'.subtype hli'
  simpa using hw.fintype_card_le_finrank

theorem rk_ker (B : Matrix (Fin m) (Fin n) F) :
    Module.finrank L (LinearMap.ker (Matrix.toLin' (B.map (algebraMap F L)))) ≤
      Module.finrank F (LinearMap.ker (Matrix.toLin' B)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (B.map (algebraMap F L)))
  have h3 := rk_range (L := L) B
  simp only [Module.finrank_fin_fun] at h1 h2
  omega

theorem eig_ker {K : Type} [Field K] (B : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.End.eigenspace (Matrix.toLin' B) μ = LinearMap.ker (Matrix.toLin' (B - μ • 1)) := by
  ext v
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem rk_eig (B : Matrix (Fin n) (Fin n) F) (μ : F) :
    Module.finrank L (Module.End.eigenspace (Matrix.toLin' (B.map (algebraMap F L))) (algebraMap F L μ)) ≤
      Module.finrank F (Module.End.eigenspace (Matrix.toLin' B) μ) := by
  have e : (B - μ • 1).map (algebraMap F L) = B.map (algebraMap F L) - algebraMap F L μ • 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.sub_apply, Matrix.smul_apply, h, Algebra.algebraMap_eq_smul_one, sub_smul]
  rw [eig_ker, eig_ker, ← e]
  exact rk_ker _

end PadicSections.G.EigenspaceScalarExtension
