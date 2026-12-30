import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.CorrectedPointEntries
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_fold (pR pI embedding_pR_eq_add_sigma_div_two embedding_pI_eq_sub_sigma_div realPart_add_delta_mul_imagPart pR_embedding_add_delta_mul pI_add_delta_mul)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}

def correctedSectionPoint (cc : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) : Q.SectionCoordinates n r (j - 1) :=
  (ShearedLowerCoordinates Q p.1 cc p.2.2.1, iwasawaCorrectedCoordinates Q p.1 p.2.1 p.2.2.1 cc, p.2.2.1, zh Q p.2.2.2 p.2.2.1 cc)

theorem left_mul (hl : j + r = n + L) (hL0 : 0 < L) (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n)
    (cc y : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) :
    Q.nCol n r j (Q.zc r L cc) * Q.uP n r (j - 1) p =
      (1 + IwasawaCorrectionMatrix Q p.1 cc p.2.2.1 - Q.δv • (IwasawaCorrectionMatrix Q p.1 cc p.2.2.1 * (LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y))) *
        Q.uP n r (j - 1) (correctedSectionPoint Q cc p) := by
  obtain ⟨X, yd, yk, z⟩ := p
  have hLr : L < r := by omega
  have hrj' : r + 1 < j := by omega
  have hL : n < j + r := by omega
  have hNE : IwasawaCorrectionMatrix Q X cc yk * (LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y) = IwasawaCorrectionMatrix Q X cc yk * LowerBlock Q n r (Q.eJ n r j) := by
    rw [Matrix.mul_add, Nm_mul_partialRowMatrix Q (X := X) (yk := yk) (cc := cc) (y := y), add_zero]
  have key := iwasawa_correction_block_identity Q (PartialColumnMatrix Q n j L cc) (Low Q n r (j - 1) X) (SectionSubLowerPart Q X yd yk - 1) (Q.nZ n r (j - 1) z - 1)
    (IwasawaCorrectionMatrix Q X cc yk) (LowerBlock Q n r (Q.eJ n r j)) Q.δv (partialColumnMatrix_mul_low Q (X := X) (cc := cc)) (Zc_mul_nZ_sub_one Q (hrj := hrj') (cc := cc) (z := z))
    (partialColumnMatrix_mul_self Q (n := n) hLr hrj.le cc) (Yf_sub_one_mul_nZ_sub_one Q (X := X) (yd := yd) (yk := yk) (z := z))
    (Yf_sub_one_mul_Zc Q (X := X) (yd := yd) (yk := yk) (hLr := hLr) (cc := cc)) (Nm_mul_Nm Q (X := X) (yk := yk) (cc := cc) (X' := X))
    (Nm_mul_low Q (X := X) (yk := yk) (cc := cc)) (lowerBlock_mul_Nm Q (X := X) (yk := yk) (cc := cc) (Y := Q.eJ n r j))
    (E_Low Q (X := X) (Y := Q.eJ n r j)) (lowerBlock_mul_sectionSubLowerPart_sub_one Q (X := X) (yd := yd) (yk := yk) (Y := Q.eJ n r j))
  have hY1 : (1 : Matrix (Fin n) (Fin n) Q.x.K) + (SectionSubLowerPart Q X yd yk - 1) = SectionSubLowerPart Q X yd yk := by abel
  rw [hY1] at key
  have lhs : Q.nCol n r j (Q.zc r L cc) * Q.uP n r (j - 1) (X, yd, yk, z) =
      (1 + PartialColumnMatrix Q n j L cc) * ((1 + Low Q n r (j - 1) X + (SectionSubLowerPart Q X yd yk - 1)) * (1 + (Q.nZ n r (j - 1) z - 1))) := by
    rw [show Q.zc r L cc = zc Q r L cc from rfl, nCol_zc_eq_one_add_partialColumnMatrix Q hLr hrj.le cc]
    simp only [QL.uP, QL.stabiliserQuotientSection, SectionSubLowerPart]
    congr 2 <;> abel
  have rhs : Q.uP n r (j - 1) (correctedSectionPoint Q cc (X, yd, yk, z)) =
      (Low Q n r (j - 1) X + Q.δv • (IwasawaCorrectionMatrix Q X cc yk * LowerBlock Q n r (Q.eJ n r j)) +
        (1 - IwasawaCorrectionMatrix Q X cc yk) * (1 - Low Q n r (j - 1) X * PartialColumnMatrix Q n j L cc) * SectionSubLowerPart Q X yd yk) *
      (1 + (Q.nZ n r (j - 1) z - 1) + PartialColumnMatrix Q n j L cc * SectionSubLowerPart Q X yd yk) := by
    simp only [correctedSectionPoint, QL.uP, QL.stabiliserQuotientSection]
    rw [uJ_corrected_eq_add_correctedSectionMatrix Q hl hLr hjn hrj' hL h2r X yd yk cc, nZ_zh_eq_add_partialColumnMatrix_mul Q hl hjn hrj' hL h2r X yd yk cc z]
    unfold CorrectedSectionMatrix
    congr 1
    abel
  rw [hNE, lhs, rhs, key]

theorem act_left (hl : j + r = n + L) (hL0 : 0 < L) (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n)
    (cc y : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nCol n r j (Q.zc r L cc) * (Q.uP n r (j - 1) p * M)) =
      Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) (correctedSectionPoint Q cc p) * M) := by
  have hLr : L < r := by omega
  have hLj : L + 1 < j := by omega
  obtain ⟨X, yd, yk, z⟩ := p
  rw [← Matrix.mul_assoc, left_mul Q hl hL0 h2r hrj hjn cc y, Matrix.mul_assoc, Ty_eq_one_add_smul Q hLr hrj y]
  refine stab_N Q _ _ _ ?_ ?_ (barM_Nm Q (X := X) (yk := yk) (cc := cc)) ?_ (Nm_mul_Nm Q (X := X) (yk := yk) (cc := cc) (X' := X))
  · rw [barM_add, lowerBlock_bar, barM_partialRowMatrix]
  · simp only [Matrix.add_mul, Matrix.mul_add, lowerBlock_sq, lowerBlock_mul_partialRowMatrix Q hrj, partialRowMatrix_mul_lowerBlock Q hLr, partialRowMatrix_mul_self Q hLj, add_zero]
  · rw [Matrix.add_mul, lowerBlock_mul_Nm Q (X := X) (yk := yk) (cc := cc), partialRowMatrix_mul_Nm Q (X := X) (yk := yk) (hLr := hLr) (cc := cc), add_zero]

theorem uP_sup (hrj : r + 1 < j) (p : Q.SectionCoordinates n r (j - 1)) (a b : Fin n) (hab : a.val + 1 = b.val) :
    Q.uP n r (j - 1) p a b = SectionSubLowerPart Q p.1 p.2.1 p.2.2.1 a b := by
  obtain ⟨X, yd, yk, z⟩ := p
  simp only [QL.uP, QL.stabiliserQuotientSection]
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · have h1 : Q.nZ n r (j - 1) z b b = 1 := by simp [QL.nZ]
    rw [h1, mul_one]
    simp only [SectionSubLowerPart, Matrix.sub_apply]
    have h2 : Low Q n r (j - 1) X a b = 0 := by
      simp only [Low, of_apply]; rw [dif_neg (by omega)]
    rw [h2, sub_zero]
  · intro t _ htb
    simp only [QL.nZ, QL.uJ, of_apply]
    rw [if_neg htb]
    split_ifs <;> first | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | (simp; done)
  · simp

theorem psi_hat (hl : j + r = n + L) (hL0 : 0 < L) (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n)
    (cc : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) :
    Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) (correctedSectionPoint Q cc p)) = Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p) := by
  have hLr : L < r := by omega
  have hrj' : r + 1 < j := by omega
  have hL : n < j + r := by omega
  obtain ⟨X, yd, yk, z⟩ := p
  unfold QL.inertSuperdiagonalCharacter
  congr 2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [uP_sup Q hrj' _ a b hab, uP_sup Q hrj' _ a b hab]
    simp only [correctedSectionPoint]
    rw [Yf_iwasawaCorrectedCoordinates_eq_Yh Q hLr hjn hrj' hL h2r X (ShearedLowerCoordinates Q X cc yk) yd yk cc]
    by_cases hm : r ≤ a.val ∧ a.val < j - 1
    · rw [correctedSectionMatrix_apply Q X yd yk cc hLr hjn a b hm.1 hm.2, Yf_apply_eq_ite_of_le Q X yd yk ⟨j, hjn⟩ b (by show b.val ≤ j; omega),
        if_neg (show ¬ ((⟨j, hjn⟩ : Fin n) = b) from fun e => by rw [← e] at hab; simp only at hab; omega)]
      have hs : ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : j + 1 ≤ t.val
        · rw [Yf_apply_eq_ite_of_le Q X yd yk t b (by omega), if_neg (fun e => by subst e; omega), mul_zero]
        · simp only [IwasawaCorrectionMatrix, of_apply]; rw [dif_neg (by omega), zero_mul]
      rw [hs]; simp
    · rw [Yh_apply_eq_Yf_outside_middle_rows Q X yd yk cc hLr a b hm]
  · rfl

end
end ArtinGaloisProofs.LeftColumnCoordinates
