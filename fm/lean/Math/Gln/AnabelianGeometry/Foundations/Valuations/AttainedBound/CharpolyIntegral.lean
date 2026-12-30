import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdNineACharA_coefInt {R K L : Type} [CommRing R] [Field K] [Field L] [Algebra R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] (y : L)
    (hy : IsIntegral R y) (i : ℕ) :
    IsIntegral R ((LinearMap.charpoly (Algebra.lmul K L y)).coeff i) := by
  classical
  set f := Algebra.lmul K L y with hf
  obtain ⟨g, hgm, hg⟩ := hy
  let b := Module.finBasis K L
  set M := LinearMap.toMatrixAlgEquiv b f with hM
  have hMe : M = LinearMap.toMatrix b b f := by
    ext i j
    rw [hM, LinearMap.toMatrixAlgEquiv_apply', LinearMap.toMatrix_apply]
  have hχ : f.charpoly = M.charpoly := by
    rw [hMe]
    exact (LinearMap.charpoly_toMatrix f b).symm
  let T := AlgebraicClosure K
  set MT := M.map (algebraMap K T) with hMT
  have hχT : f.charpoly.map (algebraMap K T) = MT.charpoly := by
    rw [hχ, hMT, Matrix.charpoly_map]
  have h1 : aeval f (g.map (algebraMap R K)) = 0 := by
    rw [hf, aeval_algHom_apply, aeval_map_algebraMap, aeval_def, hg, map_zero]
  have hgK : aeval M (g.map (algebraMap R K)) = 0 := by
    have := aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom f (g.map (algebraMap R K))
    rw [hM]
    exact this.trans (by rw [h1, map_zero])
  have hgT : aeval MT (g.map (algebraMap R T)) = 0 := by
    have e : g.map (algebraMap R T) = (g.map (algebraMap R K)).map (algebraMap K T) := by
      rw [Polynomial.map_map]; rfl
    rw [e, aeval_map_algebraMap]
    have := aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId K T) : Matrix _ _ K →ₐ[K] Matrix _ _ T)
      M (g.map (algebraMap R K))
    rw [show (AlgHom.mapMatrix (Algebra.ofId K T) : Matrix _ _ K →ₐ[K] Matrix _ _ T) M = MT from rfl]
      at this
    rw [this, hgK, map_zero]
  have hroot : ∀ x : T, MT.charpoly.IsRoot x → IsIntegral R x := by
    intro x hx
    haveI : Nonempty (Fin (Module.finrank K L)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have hsp := Matrix.mem_spectrum_of_isRoot_charpoly hx
    have h2 := spectrum.subset_polynomial_aeval MT (g.map (algebraMap R T)) ⟨x, hsp, rfl⟩
    haveI : Nonempty (Fin (Module.finrank K L)) := ⟨⟨0, Module.finrank_pos⟩⟩
    rw [hgT, spectrum.zero_eq, Set.mem_singleton_iff] at h2
    exact ⟨g, hgm, by rw [← eval_map]; exact h2⟩
  have hT := Polynomial.isIntegral_coeff_of_factors (R := R) MT.charpoly
    (by rw [(Matrix.charpoly_monic MT).leadingCoeff]; exact isIntegral_one)
    (IsAlgClosed.splits _) hroot i
  rw [← hχT, coeff_map] at hT
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K T)
    (algebraMap K T).injective).1 hT

end G
end PadicSections
