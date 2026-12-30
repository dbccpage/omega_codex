import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.CorrectedPointOnSection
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

theorem Yf_independent_of_first_arg (X X' : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K)
    (yk : TYk n r (j - 1) → Q.x.K) : SectionSubLowerPart Q X' yd yk = SectionSubLowerPart Q X yd yk := by
  refine Matrix.ext fun a b => ?_
  simp only [SectionSubLowerPart, Low, QL.uJ, Matrix.sub_apply, of_apply]
  split_ifs <;> first | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | rfl | ring1 | simp

theorem Yf_apply_eq_ite_of_le (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K)
    (yk : TYk n r (j - 1) → Q.x.K) (a b : Fin n) (h : b.val ≤ a.val) : SectionSubLowerPart Q X yd yk a b = if a = b then 1 else 0 := by
  simp only [SectionSubLowerPart, Low, QL.uJ, Matrix.sub_apply, of_apply]
  split_ifs <;> first | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | rfl | ring1 | simp

theorem Yf_apply_congr_outside_middle_rows (hL : n < j + r) (h2r : 2 * r < n) (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd yd' : TYd n r (j - 1) → Q.y.K)
    (yk : TYk n r (j - 1) → Q.x.K) (a b : Fin n) (h : ¬ (r ≤ a.val ∧ a.val < j - 1)) :
    SectionSubLowerPart Q X yd yk a b = SectionSubLowerPart Q X yd' yk a b := by
  simp only [SectionSubLowerPart, Low, QL.uJ, Matrix.sub_apply, of_apply]
  split_ifs <;> first | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | rfl | ring1 | simp

theorem Low_hat (hl : j + r = n + L) (h2r : 2 * r < n) (X : Fin (j - 1 - r) × Fin r → Q.y.K)
    (yk : TYk n r (j - 1) → Q.x.K) (cc : Fin L → Q.y.K) :
    Low Q n r (j - 1) (ShearedLowerCoordinates Q X cc yk) = Low Q n r (j - 1) X + Q.δv • (IwasawaCorrectionMatrix Q X cc yk * LowerBlock Q n r (Q.eJ n r j)) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, NE_apply Q (X := X) (yk := yk) (cc := cc) hl h2r a b]
  simp only [Low, ShearedLowerCoordinates, of_apply, smul_eq_mul]
  split_ifs <;> first | (exfalso; omega) | simp [map_add, mul_add] | skip

theorem Yf_iwasawaCorrectedCoordinates_eq_Yh (hLr : L < r) (hjn : j < n) (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n)
    (X X' : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (cc : Fin L → Q.y.K) : SectionSubLowerPart Q X' (iwasawaCorrectedCoordinates Q X yd yk cc) yk = CorrectedSectionMatrix Q X yd yk cc := by
  refine Matrix.ext fun a b => ?_
  by_cases hm : r ≤ a.val ∧ a.val < j - 1
  · by_cases hab : a.val < b.val
    · rw [Yf_apply_middle_rows Q X' _ yk hrj a b hm.1 hm.2 hab]
      have key : ∀ (x : ℕ) (hx : x < n) (x' : ℕ) (hx' : x' < n), x = a.val → x' = b.val →
          CorrectedSectionMatrix Q X yd yk cc ⟨x, hx⟩ ⟨x', hx'⟩ = CorrectedSectionMatrix Q X yd yk cc a b := by
        rintro x hx x' hx' rfl rfl; rfl
      simp only [iwasawaCorrectedCoordinates]
      simp (disch := omega) only [key]
      exact delta_mul_pI_of_pR_eq_zero Q _ (pR_Yh_eq_zero_middle_rows Q X yd yk cc hLr hjn hrj hL h2r a b hm.1 hm.2 hab)
    · rw [correctedSectionMatrix_apply Q X yd yk cc hLr hjn a b hm.1 hm.2, Yf_apply_eq_ite_of_le Q X' _ yk a b (by omega), Yf_apply_eq_ite_of_le Q X yd yk a b (by omega),
        Yf_apply_eq_ite_of_le Q X yd yk ⟨j, hjn⟩ b (by simp only; omega)]
      have hs : ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : j + 1 ≤ t.val
        · rw [Yf_apply_eq_ite_of_le Q X yd yk t b (by omega), if_neg (fun e => by subst e; omega), mul_zero]
        · simp only [IwasawaCorrectionMatrix, of_apply]; rw [dif_neg (by omega), zero_mul]
      rw [hs, if_neg (show ¬ ((⟨j, hjn⟩ : Fin n) = b) from fun e => hab (by rw [← e]; show a.val < j; omega))]
      simp
  · rw [Yh_apply_eq_Yf_outside_middle_rows Q X yd yk cc hLr a b hm, Yf_independent_of_first_arg Q X X', Yf_apply_congr_outside_middle_rows Q hL h2r X _ yd yk a b hm]

theorem uJ_corrected_eq_add_correctedSectionMatrix (hl : j + r = n + L) (hLr : L < r) (hjn : j < n) (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n)
    (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (cc : Fin L → Q.y.K) :
    Q.uJ n r (j - 1) (ShearedLowerCoordinates Q X cc yk) (iwasawaCorrectedCoordinates Q X yd yk cc) yk (fun _ => 0) =
      Low Q n r (j - 1) X + Q.δv • (IwasawaCorrectionMatrix Q X cc yk * LowerBlock Q n r (Q.eJ n r j)) + CorrectedSectionMatrix Q X yd yk cc := by
  rw [← Low_hat Q hl h2r X yk cc, ← Yf_iwasawaCorrectedCoordinates_eq_Yh Q hLr hjn hrj hL h2r X (ShearedLowerCoordinates Q X cc yk) yd yk cc]
  unfold SectionSubLowerPart
  abel

theorem nZ_zh_eq_add_partialColumnMatrix_mul (hl : j + r = n + L) (hjn : j < n) (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n)
    (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (cc : Fin L → Q.y.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Q.nZ n r (j - 1) (zh Q z yk cc) = Q.nZ n r (j - 1) z + PartialColumnMatrix Q n j L cc * SectionSubLowerPart Q X yd yk := by
  refine Matrix.ext fun a b => ?_
  have hZ : (PartialColumnMatrix Q n j L cc * SectionSubLowerPart Q X yd yk) a b =
      if h : a.val < L then Q.e.f (cc ⟨a.val, h⟩) * SectionLowerRowEntry Q yk ⟨j, hjn⟩ b else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j, hjn⟩ : Fin n)]
    · rw [Yf_apply_eq_Yk_of_le_row Q X yd yk hrj hL h2r ⟨j, hjn⟩ b (by simp)]
      simp only [PartialColumnMatrix, of_apply]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; done) | simp
    · intro t _ ht
      have : t.val ≠ j := fun e => ht (Fin.ext e)
      simp only [PartialColumnMatrix, of_apply]
      rw [dif_neg (by omega), zero_mul]
    · simp
  have hYall : ∀ (x : ℕ) (hx : x < n), x = b.val → SectionLowerRowEntry Q yk ⟨j, hjn⟩ ⟨x, hx⟩ = SectionLowerRowEntry Q yk ⟨j, hjn⟩ b := by
    rintro x hx rfl; rfl
  rw [Matrix.add_apply, hZ]
  simp only [QL.nZ, zh, of_apply]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (exfalso; simp only [Fin.ext_iff] at *; omega)
    | (simp (disch := omega) only [hYall]; done)
    | (rw [Yk_eq_zero_below_diagonal Q yk ⟨j, hjn⟩ b (show b.val < j by first | omega | (simp only [Fin.ext_iff] at *; omega))]; simp; done)
    | (simp; done)

end
end ArtinGaloisProofs.LeftColumnCoordinates
