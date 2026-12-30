import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.UnipotentAveraging

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingColumns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction

theorem column_matrix_apply {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) (a c : Fin (n + 1)) :
    (col n x : GL (Fin (n + 1)) R).val a c = (if a = c then 1 else 0) + if h : a.val < n then (if c.val = n then x ⟨a.val, h⟩ else 0) else 0 := by
  have e : (col n x : GL (Fin (n + 1)) R).val = 1 + blk (i := n) (fun p => if p.1.2.val = n then x ⟨p.1.1, p.2.1⟩ else 0) := rfl
  rw [e, Matrix.add_apply, Matrix.one_apply]
  congr 1
  simp only [blk, of_apply]
  by_cases h : a.val < n
  · by_cases hc : c.val = n
    · simp [h, hc]
    · have : ¬ n ≤ c.val := by have := c.isLt; omega
      simp [h, hc, this]
  · simp [h]

theorem main : ReductionTheory.St_mat → GeneralLinearForms.LocalZetaFunction.LastRowUnipotentIdentity := by
  intro _ R _ n j g d τ hj hj0 hz hne hd
  have hj1 : j - 1 < n + 1 := by omega
  refine ⟨fun a => τ / g.val (Fin.last n) ⟨j, hj⟩ * g.val a.castSucc ⟨j - 1, hj1⟩, ?_⟩
  apply Units.ext
  ext a b
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hd, column_matrix_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ c, g.val a c * (if c = b then (1 : R) else 0) = g.val a b := by simp
  have e2 : ∑ c, (if a = c then (1 : R) else 0) * g.val c b = g.val a b := by simp
  rw [e1, e2]
  congr 1
  rw [Finset.sum_eq_single (⟨j - 1, hj1⟩ : Fin (n + 1)), Finset.sum_eq_single (Fin.last n)]
  · have h1 : (j - 1 + 1 = j) := by omega
    by_cases ha : a.val < n
    · have hac : (⟨a.val, ha⟩ : Fin n).castSucc = a := by ext; simp
      by_cases hb : j ≤ b.val
      · simp only [h1, hb, ha, Fin.val_last, and_self, if_true, dif_pos, hac]
        field_simp
      · have : g.val (Fin.last n) b = 0 := hz b (by omega)
        simp [hb, this]
    · have hal : a = Fin.last n := by ext; have := a.isLt; simp; omega
      have : g.val a ⟨j - 1, hj1⟩ = 0 := by rw [hal]; exact hz _ (by simp; omega)
      simp [ha, this]
  · intro c _ hc
    have : c.val ≠ n := fun h => hc (by ext; simpa using h)
    simp [this]
  · simp
  · intro c _ hc
    have : ¬ (c.val + 1 = j ∧ j ≤ b.val) := fun h => hc (by ext; simp; omega)
    simp [this]
  · simp

end GeneralLinearForms.Proofs₂.SupportCuttingColumns
