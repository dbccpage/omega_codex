import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

theorem tr_holds : TraceInDualBases := by
  intro n hn J _ b D κ hκ hx M _ _ eM φ
  have : NeZero n := ⟨by omega⟩
  have key : ∀ (j : Fin b) (a : Fin b → ZMod n), κ j (∑ i, (a i).val • D i) = a j := by
    intro j a
    rw [map_sum]
    simp only [map_nsmul, hκ, nsmul_eq_mul, mul_ite, mul_one, mul_zero, ZMod.natCast_val,
      ZMod.cast_id', id, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let e : M ≃ₗ[ZMod n] (Fin b → ZMod n) :=
    { toFun := fun m i => κ i (eM m)
      map_add' := by intro x y; funext i; simp
      map_smul' := by
        intro c m; funext i
        have h1 : c • m = c.val • m := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [h1, map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      invFun := fun a => eM.symm (∑ i, (a i).val • D i)
      left_inv := by intro m; simp only; rw [← hx (eM m)]; simp
      right_inv := by intro a; funext j; simp only [AddEquiv.apply_symm_apply]; exact key j a }
  let B := Module.Basis.ofEquivFun e
  have hB : ∀ i, eM.symm (D i) = B i := by
    intro i
    apply B.repr.injective
    ext j
    rw [Module.Basis.repr_self, Module.Basis.ofEquivFun_repr_apply]
    show κ j (eM (eM.symm (D i))) = _
    rw [AddEquiv.apply_symm_apply, hκ, Finsupp.single_apply]
    rcases eq_or_ne i j with rfl | h
    · exact (if_pos rfl).trans (if_pos rfl).symm
    · simp only [if_neg h, if_neg (Ne.symm h)]
  rw [LinearMap.trace_eq_matrix_trace (ZMod n) B, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, hB]
  rfl

end KummerSubcoverDuality
end G
end PadicSections
