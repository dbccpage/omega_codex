import Gln.GaussianModel.ArthurParameters.DualGroup.DualAction
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Existence

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.DualLieAlgebra
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι}

theorem exists_basis (G : Chevalley C n) :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℂ L) (_ : FiniteDimensional ℂ L) (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.A := by
  let φ := (Int.castRingHom ℂ).mapMatrix (m := n)
  have R : Relations C.A (fun i => diagonal fun a => (G.wt a i : ℂ)) (fun i => φ (G.e i)) fun i => φ (G.f i) := by
    refine ⟨fun _ _ => (commute_diagonal _ _).lie_eq, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [← Int.cast_smul_eq_zsmul ℂ, lie_diagonal]
      exact fun a b h => by simp [G.wt_e i a b (by simpa [φ] using h)]
    · rw [← Int.cast_smul_eq_zsmul ℂ, lie_diagonal]
      exact fun a b h => by simp [G.wt_f i a b (by simpa [φ] using h), sub_eq_add_neg]
    · rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, G.lie]
      split_ifs <;> simp [φ]
  refine ⟨_, _, _, inferInstance, _, R.basis C.finite (Fintype.linearIndependent_iff.2 fun c z i => ?_), rfl⟩
  have : Fintype.linearCombination ℤ c = 0 := LinearMap.ext_on_range G.span_wt fun a => by
    simpa [Fintype.linearCombination_apply, Matrix.sum_apply, mul_comm] using congr($z a a)
  simpa using congr($this (Pi.single i 1))

theorem exists_dual (C : Cartan ι) :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℂ L) (_ : FiniteDimensional ℂ L) (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.Aᵀ :=
  exists_basis C.dual.standard

end ArthurParameters.DualLieAlgebra
