import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem exists_algEquiv_fixing_apply_eq_root {F M : Type} [Field F] [Field M] [Algebra F M] [Normal F M]
    (K : IntermediateField F M) (z w : M) (hw : aeval w (minpoly K z) = 0) :
    ∃ g : M ≃ₐ[F] M, (∀ x ∈ K, g x = x) ∧ g z = w := by
  haveI : Normal K M := Normal.tower_top_of_normal F K M
  haveI : Algebra.IsAlgebraic K M := Normal.toIsAlgebraic
  have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hmem : w ∈ (minpoly K z).aroots M := by
    rw [mem_aroots]; exact ⟨minpoly.ne_zero hz, hw⟩
  let φ : K⟮z⟯ →ₐ[K] M := (IntermediateField.algHomAdjoinIntegralEquiv K hz).symm ⟨w, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen K z) = w :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hz ⟨w, hmem⟩
  let ψ : M →ₐ[K] M := φ.liftNormal M
  let g' : M ≃ₐ[K] M := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  refine ⟨g'.restrictScalars F, fun x hx => ?_, ?_⟩
  · change ψ x = x
    have := ψ.commutes ⟨x, hx⟩
    simpa using this
  · change ψ z = w
    have := AlgHom.liftNormal_commutes φ M (IntermediateField.AdjoinSimple.gen K z)
    simpa [hφ] using this

theorem aeval_map_eq_zero_of_fixes_coeff {K M : Type} [Field K] [Field M] [Algebra K M] (p : K[X]) (z : M)
    (τ : M ≃+* M) (hτ : ∀ n, τ (algebraMap K M (p.coeff n)) = algebraMap K M (p.coeff n))
    (hz : aeval z p = 0) : aeval (τ z) p = 0 := by
  have h1 : τ (aeval z p) = aeval (τ z) p := by
    rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hτ]
  rw [← h1, hz, map_zero]

end G
end PadicSections
