import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.PointAndCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem superdiag_L1_mul_conjugateRowRemainder (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (hr0 : 0 < r) (x : Fin r → Q.x.K)
    (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : sd Q (L1 Q q.1 * ConjugateRowRemainder Q x q) = vv Q x q ⟨j, by omega⟩ := by
  rw [sd_single Q _ ⟨j - 1, by omega⟩ ⟨j, by omega⟩ (by simp; omega), L1_mul_Lr_apply Q hrj (by omega), Lr_a0 Q hrj (by omega),
    dif_neg (by simp; omega), L1_diag, one_mul]
  intro i c hic hi
  rw [L1_mul_Lr_apply Q hrj (by omega)]
  by_cases h1 : i.val < r
  · rw [L1_up Q q.1 i _ h1, if_neg hi, zero_mul]
  · by_cases h2 : j ≤ i.val
    · rw [L1_below Q q.1 i _ (by simp; omega) (by simp; omega), zero_mul]
    · have h3 : i.val ≠ j - 1 := fun h => hi (Fin.ext h)
      rw [Lr_a0 Q hrj (by omega), dif_neg (by omega), vv_eq_zero_of_lt Q x q c (by omega), mul_zero]

theorem superdiag_sectionChangeMatrix_mul_L1 (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (hr0 : 0 < r) (x : Fin r → Q.x.K)
    (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    sd Q (SectionChangeMatrix Q x q * L1 Q q.1) = Q.e.f (qq Q x q ⟨j - 1, by omega⟩ ⟨j, by omega⟩) := by
  rw [sd_single Q _ ⟨j - 1, by omega⟩ ⟨j, by omega⟩ (by simp; omega)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j, by omega⟩ : Fin n), L1_diag, mul_one, Qm_apply_eq_embedding_qq]
    · intro s _ hs
      by_cases h1 : s.val < j
      · rw [Qm_eq_zero_outside_block Q x q _ s (Or.inr (Or.inl h1)), zero_mul]
      · rw [L1_below Q q.1 s _ (by simp; exact lt_of_le_of_ne (by omega) (fun h => hs (Fin.ext h.symm))) (by simp; omega),
          mul_zero]
    · simp
  · intro i c hic hi
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s.val < j
    · rw [Qm_eq_zero_outside_block Q x q i s (Or.inr (Or.inl h1)), zero_mul]
    · by_cases h2 : i.val < r ∨ j ≤ i.val
      · rcases h2 with h2 | h2
        · rw [Qm_eq_zero_outside_block Q x q i s (Or.inl h2), zero_mul]
        · rw [Qm_eq_zero_outside_block Q x q i s (Or.inr (Or.inr h2)), zero_mul]
      · have : i.val + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
        rw [L1_below Q q.1 s c (by omega) (by omega), mul_zero]

theorem superdiag_sectionChangeLowerBlock_sub_eq_zero (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    sd Q (SectionChangeLowerBlock Q x q - Q.δv • (SectionChangeMatrix Q x q * BaseOrbitNilpotent Q n r)) = 0 := by
  refine sd_eq_zero Q _ fun i c hic => ?_
  by_cases hc : r ≤ c.val
  · exact sectionChangeLowerBlock_sub_smul_apply_of_le Q x q i c hc
  · rw [Matrix.sub_apply, Matrix.smul_apply, Bg_eq_zero_outside_block Q x q i c (Or.inl (by omega)), sectionChangeMatrix_mul_baseOrbitNilpotent_apply Q h2r,
      dif_pos (by omega), Qm_eq_zero_outside_block Q x q i _ (Or.inl (by omega))]
    simp

theorem psi_rel (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (hr0 : 0 < r) (x : Fin r → Q.x.K)
    (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) (Psi Q x q)) = Q.inertSuperdiagonalCharacter (Q.uP n r j q.1) * (Q.Dx.ψ (∑ i, x i * q.2 i) : ℂ) := by
  rw [psiM_eq_psi_superdiag, psiM_eq_psi_superdiag]
  have e1 : sd Q (Q.uP n r (j - 1) (Psi Q x q)) = sd Q (V0 Q x q) := by
    simp only [QL.uP]
    rw [superdiag_stabiliserQuotientSection_eq Q (j - 1) (by omega), shape Q h2r hrj hjn]
  have e2 : sd Q (Q.uP n r j q.1) = sd Q (L1 Q q.1) := by
    simp only [QL.uP]
    rw [superdiag_stabiliserQuotientSection_eq Q j (by omega)]; rfl
  have e3 : vv Q x q ⟨j, by omega⟩ = ∑ i, x i * q.2 i := by
    simp [vv, concatenatedUnipotentEntry]
  rw [e1, e2, changedPoint_expansion Q h2r hrj (by omega), sd_add, sd_add, sd_add, superdiag_L1_mul_conjugateRowRemainder Q h2r hrj hjn hr0, superdiag_sectionChangeMatrix_mul_L1 Q h2r hrj hjn hr0,
    superdiag_sectionChangeLowerBlock_sub_eq_zero Q h2r, add_zero, e3, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Q.triv, mul_one]
  push_cast
  rfl

end ArtinGaloisProofs.QuadraticExtensionCoordinates
