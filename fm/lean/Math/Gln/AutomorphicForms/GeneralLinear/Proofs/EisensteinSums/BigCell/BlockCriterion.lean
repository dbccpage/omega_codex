import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel)

variable {R : Type} [CommRing R] {i l : ℕ}

def mA (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : Matrix (Fin i) (Fin l) R := m.submatrix (finSumFinEquiv ∘ Sum.inl) (eC i l ∘ Sum.inl)
def mB (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : Matrix (Fin i) (Fin i) R := m.submatrix (finSumFinEquiv ∘ Sum.inl) (eC i l ∘ Sum.inr)
def mC (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : Matrix (Fin l) (Fin l) R := m.submatrix (finSumFinEquiv ∘ Sum.inr) (eC i l ∘ Sum.inl)
def lowerRightSubmatrix (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : Matrix (Fin l) (Fin i) R := m.submatrix (finSumFinEquiv ∘ Sum.inr) (eC i l ∘ Sum.inr)
theorem m_blocks (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : m = reindex finSumFinEquiv (eC i l) (fromBlocks (mA m) (mB m) (mC m) (lowerRightSubmatrix m)) := by
  ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := (eC i l).surjective s
  rcases r with r | r <;> rcases s with s | s <;> simp [mA, mB, mC, lowerRightSubmatrix]
def n12 (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : Matrix (Fin l) (Fin l) R := m.submatrix (eC i l ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inr)
def rightSummandSubmatrix (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : Matrix (Fin i) (Fin l) R := m.submatrix (eC i l ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
theorem n_blocks (m : Matrix (Fin (i + l)) (Fin (i + l)) R) : m = reindex (eC i l) finSumFinEquiv (fromBlocks (m.submatrix (eC i l ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)) (n12 m)
    (m.submatrix (eC i l ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inl)) (rightSummandSubmatrix m)) := by
  ext r s
  obtain ⟨r, rfl⟩ := (eC i l).surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  rcases r with r | r <;> rcases s with s | s <;> simp [n12, rightSummandSubmatrix]
theorem right_inv (γ : GL (Fin (i + l)) R) : mC γ.val * n12 γ⁻¹.val + lowerRightSubmatrix γ.val * rightSummandSubmatrix γ⁻¹.val = 1 := by
  have h : γ.val * γ⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have o : (1 : Matrix (Fin (i + l)) (Fin (i + l)) R) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 1) := by simp
  nth_rewrite 1 [m_blocks γ.val] at h
  nth_rewrite 1 [n_blocks γ⁻¹.val] at h
  rw [o] at h
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply] at h
  exact (fromBlocks_inj.1 ((reindex finSumFinEquiv finSumFinEquiv).injective h)).2.2.2
theorem cell_data (γ : GL (Fin (i + l)) R) (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (x : Blk (i + l) l → R) (h : γ = uni u * bl a d * wb i l * uni x) :
    d.val = mC γ.val ∧ xm x = d.inv * lowerRightSubmatrix γ.val ∧ a.val = mB γ.val - mA γ.val * (d.inv * lowerRightSubmatrix γ.val) := by
  have h0 := congrArg Units.val h
  rw [bigCell_val_eq_fromBlocks] at h0
  nth_rewrite 1 [m_blocks γ.val] at h0
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 ((reindex finSumFinEquiv (eC i l)).injective h0)
  have hx : xm x = d.inv * lowerRightSubmatrix γ.val := by rw [h4, ← Matrix.mul_assoc, d.inv_val, Matrix.one_mul]
  refine ⟨h3.symm, hx, ?_⟩
  rw [h2, h1, ← hx]; simp [Matrix.mul_assoc]
theorem cell_iff (γ : GL (Fin (i + l)) R) : (∃ (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (x : Blk (i + l) l → R), γ = uni u * bl a d * wb i l * uni x) ↔ IsUnit (mC γ.val) := by
  constructor
  · rintro ⟨u, a, d, x, h⟩
    rw [← (cell_data γ u a d x h).1]; exact d.isUnit
  · intro h
    obtain ⟨a, ha⟩ := cell_of γ (mA γ.val) (mB γ.val) h.unit (lowerRightSubmatrix γ.val) (m_blocks γ.val)
    exact ⟨_, a, _, _, ha⟩
theorem c_inv (γ : GL (Fin (i + l)) R) (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (x : Blk (i + l) l → R) (h : γ = uni u * bl a d * wb i l * uni x) :
    mC γ.val * (n12 γ⁻¹.val + xm x * rightSummandSubmatrix γ⁻¹.val) = 1 := by
  obtain ⟨h1, h2, _⟩ := cell_data γ u a d x h
  have h3 : lowerRightSubmatrix γ.val = mC γ.val * xm x := by rw [h2, ← h1, ← Matrix.mul_assoc, d.val_inv, Matrix.one_mul]
  have := right_inv γ
  rw [h3] at this
  rw [Matrix.mul_add, ← Matrix.mul_assoc]; exact this

end GeneralLinearForms.Proofs₂.EisensteinSectionContinuity
