import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem lastRow_eq_row_pred {R : Type} [CommRing R] {m : ℕ} (hm0 : 0 < m) (g : GL (Fin m) R) :
    lastRow₄ g = g.val ⟨m - 1, by omega⟩ := by
  funext i
  simp only [lastRow₄, lastEntry]
  rw [Finset.sum_apply, Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · simp only [show m - 1 + 1 = m by omega, if_true]
  · intro b _ hb
    have : b.val + 1 ≠ m := fun e => hb (Fin.ext (by simp; omega))
    simp [this]
  · simp

theorem map_diagonalGL_eq_one (hm : St_mat) {R R' : Type} [CommRing R] [CommRing R'] {N : ℕ} (f : R →+* R') (t : Fin N → Rˣ)
    (ht : ∀ i, f (t i).val = 1) : GeneralLinearGroup.map f (dg t) = 1 := by
  rw [((hm R N).map R' f).2.2.1 t]
  have : (fun i => Units.map f.toMonoidHom (t i)) = fun _ => 1 := funext fun i => Units.ext (ht i)
  rw [this]
  refine Units.ext ?_
  simp [dg]

theorem pinf_eq_one_of_pinf_iota_eq_one {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Ext k k') (x : Ad k)
    (hx : pinf (X.ι x) = 1) : pinf x = 1 := by
  have h1 : X.ιE (pinf x - 1) = 0 := by rw [map_sub, map_one, ← X.inf, hx, sub_self]
  have h2 := X.iso (pinf x - 1)
  rw [h1, norm_zero] at h2
  exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm)

theorem upperBlock_mul_diagonalGL_comm (hm : St_mat) {R : Type} [CommRing R] {m n : ℕ} (h : m ≤ n) (b : GL (Fin m) R) (s : Fin n → Rˣ)
    (hs : ∀ i : Fin n, i.val < m → s i = 1) : up h b * dg s = dg s * up h b := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, Units.val_mul]
  change ((up h b).val * diagonal (fun a => ((s a : Rˣ) : R)) : Matrix (Fin n) (Fin n) R) i j =
    (diagonal (fun a => ((s a : Rˣ) : R)) * (up h b).val : Matrix (Fin n) (Fin n) R) i j
  rw [mul_diagonal, diagonal_mul, ((hm R n).up m h b).2.2.2.2 i j]
  split_ifs with e e'
  · rw [hs i e.1, hs j e.2]; simp
  · subst e'; ring
  · simp

end GeneralLinearForms.Proofs₂.TestFunctionLowerBound
