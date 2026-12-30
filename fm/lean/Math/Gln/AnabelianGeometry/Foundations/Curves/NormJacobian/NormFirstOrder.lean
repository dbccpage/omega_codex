import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.Linearisation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem norm_one_add_mul_eq_trace_expansion {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : L) : ∃ R : K[X], ∀ r : K,
      Algebra.norm K (1 + algebraMap K L r * x) = 1 + Algebra.trace K L x * r + R.eval r * r ^ 2 := by
  classical
  let b := Module.finBasis K L
  refine ⟨(Matrix.det (1 + (X : K[X]) • (Algebra.leftMulMatrix b x).map C)).divX.divX, fun r => ?_⟩
  rw [Algebra.norm_eq_matrix_det b, Algebra.trace_eq_matrix_trace b, map_add, map_one, map_mul,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Matrix.det_one_add_smul r _

variable {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb] {s : ℕ}

theorem affineFunctionFamily_mul_const (fb : Fin (s + 1) → Fb) (u : Fin s → k) (ε : k) :
    AffineFunctionFamily fb (fun r => u r * ε) =
      fb 0 + algebraMap k Fb ε * ∑ r : Fin s, algebraMap k Fb (u r) * fb r.succ := by
  unfold AffineFunctionFamily
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul]; ring

theorem coeff_one_eval_eq_aeval_firstOrderCoeff (tb : Fb) (B : (k[X])[X]) :
    (eval₂ (mapRingHom (algebraMap k Fb)) (C tb) B).coeff 1 = aeval tb (FirstOrderCoeff B) := by
  rw [eval₂_eq_sum_range, finsetSum_coeff]
  have hdeg : (FirstOrderCoeff B).natDegree < B.natDegree + 1 := by
    apply Nat.lt_succ_of_le
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [firstOrderCoeff_coeff, coeff_eq_zero_of_natDegree_lt hN, coeff_zero]
  rw [aeval_eq_sum_range' hdeg]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_pow, coeff_mul_C, coe_mapRingHom, coeff_map, firstOrderCoeff_coeff, Algebra.smul_def]

theorem eval_eval_mapRingHom_eq_map_evalRingHom (tb : Fb) (B : (k[X])[X]) (ε : k) :
    (eval₂ (mapRingHom (algebraMap k Fb)) (C tb) B).eval (algebraMap k Fb ε) =
      eval₂ (algebraMap k Fb) tb (B.map (evalRingHom ε)) := by
  rw [← coe_evalRingHom, Polynomial.hom_eval₂, eval₂_map]
  congr 1
  · ext q <;> simp
  · simp

end G
end PadicSections
