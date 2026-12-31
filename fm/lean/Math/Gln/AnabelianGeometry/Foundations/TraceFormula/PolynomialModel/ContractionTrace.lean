import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ContractTraceFormula

open Polynomial Module

variable {R : Type} [CommRing R]

theorem trace_contract {Q N : ℕ} (hQ : Q ≠ 0) (G : R[X]) (Φ : Module.End R R[X])
    (hΦ : ∀ Y, Φ Y = contract Q (G * Y))
    (hst : ∀ x ∈ degreeLT R (N + 1), Φ x ∈ degreeLT R (N + 1)) :
    LinearMap.trace R _ (Φ.restrict hst) =
      ∑ j ∈ Finset.range (N + 1), G.coeff (j * Q - j) := by
  classical
  let b : Basis (Fin (N + 1)) R (degreeLT R (N + 1)) :=
    (Pi.basisFun R _).map (degreeLTEquiv R (N + 1)).symm
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : (X ^ (j : ℕ) : R[X]) ∈ degreeLT R (N + 1) := by
    rw [mem_degreeLT]
    exact (degree_X_pow_le _).trans_lt (WithBot.coe_lt_coe.2 j.isLt)
  have he : degreeLTEquiv R (N + 1) ⟨X ^ (j : ℕ), hmem⟩ = Pi.single j 1 := by
    funext i
    simp only [degreeLTEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow,
      Pi.single_apply, Fin.ext_iff]
  have hbj : b j = ⟨X ^ (j : ℕ), hmem⟩ := by
    simp only [b, Basis.map_apply, Pi.basisFun_apply]
    rw [← he, LinearEquiv.symm_apply_apply]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbj, Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
  show ((Φ (X ^ (j : ℕ)) : R[X])).coeff j = _
  rw [hΦ, coeff_contract hQ, coeff_mul_X_pow', if_pos (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hQ))]

end ContractTraceFormula
end Hzk
end G
end PadicSections
