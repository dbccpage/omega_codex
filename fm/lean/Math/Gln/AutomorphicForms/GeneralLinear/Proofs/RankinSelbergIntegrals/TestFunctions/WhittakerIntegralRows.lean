import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section pure
variable {R : Type} [CommRing R] {m n : ℕ}

theorem lastEntry_eq_of_pos {α : Type} [AddCommMonoid α] (hm : 0 < m) (x : Fin m → α) : lastEntry x = x ⟨m - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [if_pos]; show m - 1 + 1 = m; omega
  · intro b _ hb
    rw [if_neg]; intro e; apply hb; ext; show b.val = m - 1; omega
  · simp

theorem lastRow_eq_of_pos₂ (hm : 0 < m) (g : GL (Fin m) R) : lastRow₄ g = g.val ⟨m - 1, by omega⟩ := lastEntry_eq_of_pos hm _

theorem lastRow_diagonalGL_mul (hm : 0 < m) (s : Fin m → Rˣ) (g : GL (Fin m) R) :
    lastRow₄ (dg s * g) = fun j => (s ⟨m - 1, by omega⟩ : R) * lastRow₄ g j := by
  rw [lastRow_eq_of_pos₂ hm, lastRow_eq_of_pos₂ hm]; ext j
  show ((diagonal fun i => (s i : R)) * g.val) _ j = _
  rw [diagonal_mul]

theorem lastRow_one_last_eq_one (hm : 0 < m) : lastRow₄ (1 : GL (Fin m) R) ⟨m - 1, by omega⟩ = 1 := by
  rw [lastRow_eq_of_pos₂ hm]; simp

theorem lastRow_one_apply_eq_ite (hm : 0 < m) (j : Fin m) : lastRow₄ (1 : GL (Fin m) R) j = if (⟨m - 1, by omega⟩ : Fin m) = j then 1 else 0 := by
  rw [lastRow_eq_of_pos₂ hm]; simp [one_apply]

theorem up_tau (Mt : MatApi R n) (h : m ≤ n) (a : GL (Fin m) R) (s : Fin n → Rˣ) :
    up h a * dg (fun i => if i.val < m then 1 else s i) = dg (fun i => if i.val < m then 1 else s i) * up h a := by
  apply Units.ext; ext i j
  show ((up h a).val * (diagonal _ : Matrix (Fin n) (Fin n) R)) i j = ((diagonal _ : Matrix (Fin n) (Fin n) R) * (up h a).val) i j
  rw [mul_diagonal, diagonal_mul, (Mt.up m h a).2.2.2.2 i j]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp [hi, hj]
  · have : i ≠ j := fun e => hj (e ▸ hi)
    simp [hi, hj, this]
  · have : i ≠ j := fun e => hi (e ▸ hj)
    simp [hi, hj, this]
  · by_cases e : i = j
    · subst e; simp [hi, mul_comm]
    · simp [hi, hj, e]

theorem blockEmbedding_diagonal_mul_tail_eq_diagonal (Mt : MatApi R n) (h : m ≤ n) (s : Fin m → Rˣ) (t' : Fin n → Rˣ) (ht : ∀ i, t' (Fin.castLE h i) = s i) :
    up h (dg s) * dg (fun i => if i.val < m then 1 else t' i) = dg t' := by
  apply Units.ext; ext i j
  show ((up h (dg s)).val * (diagonal _ : Matrix (Fin n) (Fin n) R)) i j = (diagonal fun i => (t' i : R)) i j
  rw [mul_diagonal, (Mt.up m h (dg s)).2.2.2.2 i j]
  by_cases e : i = j
  · subst e
    by_cases hi : i.val < m
    · have := ht ⟨i, hi⟩
      have e2 : Fin.castLE h ⟨i, hi⟩ = i := rfl
      rw [e2] at this
      simp [hi, dg, this]
    · simp [hi]
  · by_cases hi : i.val < m ∧ j.val < m
    · have : (⟨i, hi.1⟩ : Fin m) ≠ ⟨j, hi.2⟩ := fun e' => e (Fin.ext (by simpa using e'))
      simp [hi, dg, e, this]
    · simp [hi, e]
end pure

section loc
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem vec_int (B : AdeleComponentProperties k) (v : Pl k) (r : Fin m → v.adicCompletion k) (A : Matrix (Fin m) (Fin m) (v.adicCompletion k))
    (hr : ∀ i, ‖r i‖ ≤ 1) (hA : ∀ a b, ‖A a b‖ ≤ 1) (j : Fin m) : ‖(r ᵥ* A) j‖ ≤ 1 := by
  rw [(B.nrm v _).1]
  simp only [vecMul, dotProduct]
  exact sum_mem fun i _ => mul_mem ((B.nrm v _).1.1 (hr i)) ((B.nrm v _).1.1 (hA i j))

theorem norm_lastRow_mul_integralGL_le_one (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) {v : Pl k} (Mt : MatApi (v.adicCompletion k) m) (a κ : GL (Fin m) (v.adicCompletion k)) (hκ : κ ∈ KO v m)
    (h : ∀ i, ‖lastRow₄ a i‖ ≤ 1) (i : Fin m) : ‖lastRow₄ (a * κ) i‖ ≤ 1 := by
  rw [Mt.lrow]
  exact vec_int B v _ _ h (fun a b => (((C.ko v κ).1 hκ) a b).1) i
end loc
end GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff
