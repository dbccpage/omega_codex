import Mathlib
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open Matrix
noncomputable section

theorem det_mul_eq_prod_diag_mul_of_blockTriangular {K : Type} [Field K] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (R : ι → Fin d → K) (hli : LinearIndependent K R)
    (hsp : ⊤ ≤ Submodule.span K (Set.range R)) :
    ∃ l : K, l ≠ 0 ∧ ∀ (s : K →+* K) (M : Matrix (Fin d) (Fin d) K) (D : Matrix ι ι K),
      D.BlockTriangular id → (∀ i, R i ᵥ* M = ∑ i', D i i' • fun j => s (R i' j)) →
      M.det * l = (∏ i, D i i) * s l := by
  classical
  let B := Module.Basis.mk hli hsp
  have hc : Fintype.card ι = d := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  let e : ι ≃ Fin d := Fintype.equivFinOfCardEq hc
  let Φ : Matrix ι ι K := Matrix.of fun i j => R i (e j)
  have hli2 : LinearIndependent K (fun i => Φ i) := by
    have := hli.map' (LinearEquiv.funCongrLeft K K e).toLinearMap
      (LinearEquiv.ker (LinearEquiv.funCongrLeft K K e))
    exact this
  have hu : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli2)
  refine ⟨Φ.det, hu.ne_zero, fun s M D hD hR => ?_⟩
  have hΦ : Φ * M.submatrix e e = D * Φ.map s := by
    ext i j
    have h := congrFun (hR i) (e j)
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, Φ]
    rw [← h]
    exact Equiv.sum_comp e (fun l => R i l * M l (e j))
  have h1 := congrArg Matrix.det hΦ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_of_upperTriangular hD] at h1
  have h2 : (Φ.map s).det = s Φ.det := by
    rw [RingHom.map_det]
    rfl
  rw [h2] at h1
  rw [mul_comm, h1]

theorem zpow_sum_eq_prod_zpow {G : Type} [CommGroup G] (u : G) {ι : Type} (s : Finset ι) (k : ι → ℤ) :
    u ^ (∑ i ∈ s, k i) = ∏ i ∈ s, u ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, _root_.zpow_add, ih]

end
end AbsoluteGrothendieck.DeterminantFactorization.De
