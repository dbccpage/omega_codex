import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.Columns
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {R : Type} [CommRing R] {n m p : ℕ}

theorem uni_of (w : GL (Fin n) R) (h : ∀ a c : Fin n, ¬ (a.val < p ∧ p ≤ c.val) → w.val a c = if a = c then 1 else 0) :
    ∃ x : Blk n p → R, w = uni x := by
  refine ⟨fun q => w.val q.1.1 q.1.2, Units.ext ?_⟩
  ext a c
  show _ = (1 + blk _ : Matrix (Fin n) (Fin n) R) a c
  rw [Matrix.add_apply, Matrix.one_apply]
  simp only [blk, of_apply]
  by_cases e : a.val < p ∧ p ≤ c.val
  · have : a ≠ c := by intro e'; rw [e'] at e; omega
    simp [e, this]
  · rw [h a c e]; simp [e]

theorem up_uni (hm : MatApi R (m + 1)) (x : Blk m p → R) : ∃ x' : Blk (m + 1) p → R, up m.le_succ (uni x) = uni x' := by
  refine uni_of _ fun a c h => ?_
  rw [(hm.up m m.le_succ (uni x)).2.2.2.2 a c]
  by_cases e : a.val < m ∧ c.val < m
  · rw [dif_pos e]
    show (1 + blk x : Matrix (Fin m) (Fin m) R) _ _ = _
    rw [Matrix.add_apply, Matrix.one_apply]
    simp only [blk, of_apply]
    rw [dif_neg h, add_zero]
    simp [Fin.ext_iff]
  · rw [dif_neg e]

theorem col_uni (hp : p ≤ m) (y : Fin m → R) (hy : ∀ r : Fin m, p ≤ r.val → y r = 0) : ∃ x' : Blk (m + 1) p → R, (col m y : GL (Fin (m + 1)) R) = uni x' := by
  refine uni_of _ fun a c h => ?_
  rw [GeneralLinearForms.Proofs₂.SupportCuttingColumns.column_matrix_apply]
  by_cases e : a.val < m
  · rw [dif_pos e]
    by_cases e' : c.val = m
    · rw [if_pos e', hy _ (by show p ≤ a.val; omega), add_zero]
    · rw [if_neg e', add_zero]
  · rw [dif_neg e, add_zero]

theorem col_up (hm : MatApi R (m + 1)) (a : GL (Fin m) R) (b : Fin m → R) :
    (col m b : GL (Fin (m + 1)) R) * up m.le_succ a = col m (b - a.val *ᵥ b) * up m.le_succ a * col m b := by
  rw [mul_assoc, (hm.cj m m.le_succ a b).1, ← mul_assoc, ← (hm.col m _ _).2.1, sub_add_cancel]

def FixesCoordinatesFrom (p : ℕ) (a : GL (Fin m) R) : Prop := ∀ (b : Fin m → R) (r : Fin m), p ≤ r.val → (a.val *ᵥ b) r = b r

theorem fixesCoordinatesFrom_mul (a a' : GL (Fin m) R) (h : FixesCoordinatesFrom p a) (h' : FixesCoordinatesFrom p a') : FixesCoordinatesFrom p (a * a') := by
  intro b r hr
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, h _ r hr, h' _ r hr]

theorem fixesCoordinatesFrom_pow (a : GL (Fin m) R) (h : FixesCoordinatesFrom p a) (j : ℕ) : FixesCoordinatesFrom p (a ^ j) := by
  induction j with
  | zero => intro b r _; simp
  | succ j ih => rw [pow_succ]; exact fixesCoordinatesFrom_mul _ _ ih h

theorem Fx_uni₂ (x : Blk m p → R) : FixesCoordinatesFrom p (uni x) := by
  intro b r hr
  show ((1 + blk x : Matrix (Fin m) (Fin m) R) *ᵥ b) r = b r
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  have : (blk x *ᵥ b) r = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ¬ (r.val < p ∧ p ≤ c.val) := by omega
    simp [blk, this]
  rw [this, add_zero]

theorem Fx_dia₂ (t : Rˣ) : FixesCoordinatesFrom p (blockScalarDiagonal p t : GL (Fin m) R) := by
  intro b r hr
  show ((diagonal fun a : Fin m => if a.val < p then (t : R) else 1) *ᵥ b) r = b r
  rw [Matrix.mulVec_diagonal, if_neg (by omega), one_mul]

theorem step (hm : MatApi R (m + 1)) (hp : p ≤ m) (a : GL (Fin m) R) (ha : FixesCoordinatesFrom p a) (b : Fin m → R) :
    ∃ x' : Blk (m + 1) p → R, (col m b : GL (Fin (m + 1)) R) * up m.le_succ a = uni x' * up m.le_succ a * col m b := by
  obtain ⟨x', hx'⟩ := col_uni (R := R) hp (b - a.val *ᵥ b) fun r hr => by rw [Pi.sub_apply, ha b r hr, sub_self]
  exact ⟨x', by rw [col_up hm, hx']⟩

theorem exists_mirabolic_decomposition (hm : MatApi R (m + 1)) (g : GL (Fin (m + 1)) R) (hg : IsUnipotentFromRow m g) : ∃ (b : Fin m → R) (h₀ : GL (Fin m) R), g = col m b * up m.le_succ h₀ := by
  obtain ⟨y, a, hy, rfl⟩ := (hm.qz m m.le_succ g).1 hg
  obtain ⟨x, y', hy', rfl⟩ := hm.zc m y hy
  rw [((hm.z0 y').2.2.2.1).1 hy', one_mul]
  exact ⟨x, a, rfl⟩
end

end GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
