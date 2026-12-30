import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.VectorSupport
import Gln.AutomorphicForms.GeneralLinear.Proofs.IntegralMatrices.MaximalCompactMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem diagonalGL_pi_one (hm : St_mat) {R : Type} [CommRing R] {n : ℕ} : (dg (1 : Fin n → Rˣ) : GL (Fin n) R) = 1 := by
  have h1 := (hm R n).dg.1 1 1
  simp only [mul_one] at h1
  exact mul_eq_left.1 h1.symm

section one
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem infiniteComponent_diagonalGL_eq_one (hm : St_mat) (t : Fin m → (Ad k)ˣ) (ht : ∀ i, pinf (t i).val = 1) : glInfiniteComponent (dg t : G k m) = 1 := by
  have e := ((hm (Ad k) m).map (EE k) pinf).2.2.1 t
  have e2 : (fun i => Units.map pinf.toMonoidHom (t i)) = (1 : Fin m → (EE k)ˣ) :=
    funext fun i => Units.ext (by simpa using ht i)
  show GeneralLinearGroup.map pinf (dg t) = 1
  rw [e, e2, diagonalGL_pi_one hm]

theorem localComponent_diagonalGL_eq_one (hm : St_mat) (v : Pl k) (t : Fin m → (Ad k)ˣ) (ht : ∀ i, pv v (t i).val = 1) : gv v (dg t : G k m) = 1 := by
  have e := ((hm (Ad k) m).map (v.adicCompletion k) (pv v)).2.2.1 t
  have e2 : (fun i => Units.map (pv v).toMonoidHom (t i)) = (1 : Fin m → (v.adicCompletion k)ˣ) :=
    funext fun i => Units.ext (by simpa using ht i)
  show GeneralLinearGroup.map (pv v) (dg t) = 1
  rw [e, e2, diagonalGL_pi_one hm]

theorem diagonalGL_mul_comm_of_at (hc : St_cmp) (hm : St_mat) {S : Set (Pl k)} (t : Fin m → (Ad k)ˣ) (h1 : ∀ i, pinf (t i).val = 1)
    (h2 : ∀ v ∈ S, ∀ i, pv v (t i).val = 1) {g : G k m} (hg : IsTrivialOff S g) : dg t * g = g * dg t := by
  apply (hc k m).ext
  · rw [map_mul, map_mul, infiniteComponent_diagonalGL_eq_one hm t h1, one_mul, mul_one]
  · intro v
    by_cases hv : v ∈ S
    · rw [map_mul, map_mul, localComponent_diagonalGL_eq_one hm v t (h2 v hv), one_mul, mul_one]
    · rw [map_mul, map_mul, hg v hv, one_mul, mul_one]

theorem lastRow_diagonalGL_eq_lastRow_one (t : Fin m → (Ad k)ˣ) (ht : ∀ i : Fin m, i.val + 1 = m → t i = 1) :
    lastRow₄ (dg t : G k m) = lastRow₄ (1 : G k m) := by
  funext b
  simp only [lastRow₄, lastEntry, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.val + 1 = m
  · simp only [if_pos ha]
    simp [dg, Matrix.diagonal_apply, Matrix.one_apply, ht a ha]
  · simp only [if_neg ha]

theorem lastRow_dg_mul_of_last_eq_one (hm : St_mat) (t : Fin m → (Ad k)ˣ) (ht : ∀ i : Fin m, i.val + 1 = m → t i = 1) (g : G k m) :
    lastRow₄ (dg t * g) = lastRow₄ g := by
  rw [(hm (Ad k) m).lrow, lastRow_diagonalGL_eq_lastRow_one t ht, ← (hm (Ad k) m).lrow, one_mul]
end one

section two
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem embed_diag_mul_tail_eq_diag (hm : St_mat) (X : Ext k k') (h : m ≤ n) (t : Fin m → (Ad k)ˣ) (t' : Fin n → (Ad k')ˣ)
    (ht : ∀ i, t' (Fin.castLE h i) = X.ιu (t i)) : X.j h (dg t) * tau m t' = dg t' := by
  have e1 : X.j h (dg t) = up h (dg fun i => X.ιu (t i)) := by
    show up h (GeneralLinearGroup.map X.ι (dg t)) = _
    rw [((hm (Ad k) m).map (Ad k') X.ι).2.2.1 t]
    rfl
  rw [e1]
  apply Units.ext
  ext a b
  rw [Units.val_mul]
  change ((up h (dg fun i => X.ιu (t i))).val * Matrix.diagonal (fun i : Fin n =>
    (((if i.val < m then 1 else t' i : (Ad k')ˣ)) : Ad k'))) a b = Matrix.diagonal (fun i => (t' i : Ad k')) a b
  rw [Matrix.mul_diagonal, ((hm (Ad k') n).up m h _).2.2.2.2 a b]
  by_cases e : a.val < m ∧ b.val < m
  · rw [dif_pos e]
    have hb : b.val < m := e.2
    simp only [dg, Matrix.diagonal_apply, if_pos hb, Units.val_one, mul_one]
    by_cases hab : a = b
    · subst hab
      have := ht ⟨a.val, e.1⟩
      have hc : (Fin.castLE h ⟨a.val, e.1⟩ : Fin n) = a := Fin.ext rfl
      rw [hc] at this
      simp [this]
    · have hab' : (⟨a.val, e.1⟩ : Fin m) ≠ ⟨b.val, e.2⟩ := fun h' => hab (Fin.ext (Fin.mk.inj h'))
      simp [hab, hab']
  · rw [dif_neg e]
    by_cases hab : a = b
    · subst hab
      have : ¬ a.val < m := fun h' => e ⟨h', h'⟩
      simp [this]
    · simp [hab]
end two

end GeneralLinearForms.Proofs₂.TestFunctionSupport
