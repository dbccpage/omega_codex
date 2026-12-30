import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.NormFirstOrder

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb] {s : ℕ}

theorem norm_family_jacobi_formula [Infinite k] (tb : Fb)
    [FiniteDimensional (IntermediateField.adjoin k ({tb} : Set Fb)) Fb]
    (fb : Fin (s + 1) → Fb) (hf0 : fb 0 ≠ 0) (Th : Polynomial (MvPolynomial (Fin s) k))
    (hTh : ∀ cb : Fin s → k, Polynomial.eval₂ (algebraMap k Fb) tb (Th.map (MvPolynomial.eval cb)) =
        ((Algebra.norm (IntermediateField.adjoin k ({tb} : Set Fb)) (AffineFunctionFamily fb cb) : _) : Fb))
    (u : Fin s → k) :
    aeval tb (LineSubstFirstOrderCoeff Th u) =
      ((Algebra.norm (IntermediateField.adjoin k ({tb} : Set Fb)) (fb 0) : _) : Fb) *
        ((Algebra.trace (IntermediateField.adjoin k ({tb} : Set Fb)) Fb
          ((∑ r : Fin s, algebraMap k Fb (u r) * fb r.succ) / fb 0) : _) : Fb) := by
  set K' := IntermediateField.adjoin k ({tb} : Set Fb)
  set h := ∑ r : Fin s, algebraMap k Fb (u r) * fb r.succ
  set x := h / fb 0
  obtain ⟨R, hR⟩ := norm_one_add_mul_eq_trace_expansion (K := K') (L := Fb) x
  set N0 : Fb := ((Algebra.norm K' (fb 0) : K') : Fb)
  set T1 : Fb := ((Algebra.trace K' Fb x : K') : Fb)
  set Λ := eval₂ (mapRingHom (algebraMap k Fb)) (C tb) (LineSubstPolynomial Th u)
  set Ξ : Fb[X] := C N0 * (1 + C T1 * X + R.map (algebraMap K' Fb) * X ^ 2)
  have hev : ∀ ε : k, Λ.eval (algebraMap k Fb ε) = Ξ.eval (algebraMap k Fb ε) := by
    intro ε
    rw [eval_eval_mapRingHom_eq_map_evalRingHom, lineSubstPolynomial_map_evalRingHom, hTh, affineFunctionFamily_mul_const]
    have hfx : fb 0 + algebraMap k Fb ε * h =
        fb 0 * (1 + algebraMap K' Fb (algebraMap k K' ε) * x) := by
      rw [← IsScalarTower.algebraMap_apply]
      simp only [x]
      field_simp
    rw [hfx, map_mul, hR]
    simp only [Ξ, eval_mul, eval_C, eval_add, eval_one, eval_X, eval_pow, eval_map, N0, T1]
    rw [IsScalarTower.algebraMap_apply k K' Fb ε, eval₂_at_apply]
    push_cast
    rfl
  have hΛ : Λ = Ξ := eq_of_infinite_eval_eq Λ Ξ
    ((Set.infinite_range_of_injective (algebraMap k Fb).injective).mono
      (by rintro _ ⟨ε, rfl⟩; exact hev ε))
  have h1 := congrArg (fun P : Fb[X] => P.coeff 1) hΛ
  simp only [Λ, coeff_one_eval_eq_aeval_firstOrderCoeff] at h1
  rw [LineSubstFirstOrderCoeff, h1]
  simp only [Ξ, coeff_C_mul, coeff_add, coeff_one, coeff_C_mul_X, coeff_mul_X_pow']
  simp

end G
end PadicSections
