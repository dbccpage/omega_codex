import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.ArgumentsAgree
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

section sd
variable {K : Type} [Field K]

def sdM {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : K := ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then M i j else 0

def superdiagonalEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i : ℕ) : K := if h : i + 1 < n then M ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0

theorem superdiagonalSum_eq_sum_range {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : sdM M = ∑ i ∈ Finset.range n, superdiagonalEntry M i := by
  rw [sdM, ← Fin.sum_univ_eq_sum_range (superdiagonalEntry M)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [superdiagonalEntry]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro e; have := j.isLt; omega

theorem superdiagonalSum_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : sdM (A - B) = sdM A - sdM B := by
  simp only [sdM, ← Finset.sum_sub_distrib, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem superdiagonalEntry_unitriangularMatrix_inv {r : ℕ} (b : QL.Tri r → K) (i : ℕ) : superdiagonalEntry (QL.uT0 b)⁻¹ i = - superdiagonalEntry (QL.uT0 b) i := by
  simp only [superdiagonalEntry]
  split_ifs with h
  · have e := congrFun (congrFun (Matrix.nonsing_inv_mul (QL.uT0 b) (by rw [det_unitriangularMatrix₂]; exact isUnit_one))
      ⟨i, by omega⟩) ⟨i + 1, h⟩
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg (by simp [Fin.ext_iff])] at e
    rw [Finset.sum_eq_add (⟨i, by omega⟩ : Fin r) ⟨i + 1, h⟩ (by simp [Fin.ext_iff])] at e
    · rw [unitriangularMatrix_inv_apply_self, one_mul] at e
      have hd : QL.uT0 b ⟨i + 1, h⟩ ⟨i + 1, h⟩ = 1 := by simp [QL.uT0]
      rw [hd, mul_one] at e
      linear_combination e
    · intro k _ hk
      rcases lt_trichotomy k.val i with hk1 | hk1 | hk1
      · rw [blockTriangular_unitriangularMatrix_inv b (show k < ⟨i, by omega⟩ from hk1), zero_mul]
      · exact absurd (Fin.ext hk1) hk.1
      · have : ¬ k.val < i + 1 + 0 := by
          intro hh; have : k.val ≠ i + 1 := fun e => hk.2 (Fin.ext e); omega
        have h2 : ⟨i + 1, h⟩ < k := by
          show i + 1 < k.val
          have : k.val ≠ i + 1 := fun e => hk.2 (Fin.ext e); omega
        simp only [QL.uT0, Matrix.of_apply, h2.ne', if_false, dif_neg (not_lt.2 h2.le), mul_zero]
    · simp
    · simp
  · simp

end sd

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem e3_lo {n r : ℕ} (h : 2 * r ≤ n) (i : ℕ) (hi : i < r) :
    e3 n r h ⟨i, by omega⟩ = .inl (.inl ⟨i, hi⟩) := by
  simp [e3, hi]
theorem e3_mid {n r : ℕ} (h : 2 * r ≤ n) (i : ℕ) (hi : r ≤ i) (hi2 : i < n - r) :
    e3 n r h ⟨i, by omega⟩ = .inl (.inr ⟨i - r, by omega⟩) := by
  simp [e3, hi2, show ¬ i < r by omega]
theorem e3_hi {n r : ℕ} (h : 2 * r ≤ n) (i : ℕ) (hi : n - r ≤ i) (hi2 : i < n) :
    e3 n r h ⟨i, hi2⟩ = .inr ⟨i - (n - r), by omega⟩ := by
  simp [e3, show ¬ i < r by omega, show ¬ i < n - r by omega]

theorem mul_Zm_apply_zero_col {n r : ℕ} (h : 2 * r < n) (A : Matrix (Fin r) (Fin r) Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K)
    (i : Fin r) (l : Fin (n - 2 * r)) (hl : l.val = 0) : (A * MiddleColumnEntries h zz) i l = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [MiddleColumnEntries, hl]

theorem side_pt {n r : ℕ} (h : 2 * r < n) (hr : 0 < r) (a X : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K)
    (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K) (i : ℕ) :
    superdiagonalEntry (Q.splitLocalYElement n r (middleCoordsOf Q bA) (outerCoordsOf Q h a X z bB zz) - Q.splitUnipotentSection n r bA bB zz) i =
      (if i = r - 1 then z ⟨r - 1, by omega⟩ else 0) - (if n - r ≤ i then superdiagonalEntry (Ybr h bB) (i - (n - r)) else 0) := by
  obtain ⟨e1, e2, e3'⟩ := blocks_outerCoordsOf Q h a X z bB zz
  rw [splitLocalYElement_eq_submatrix_fromBlocks Q h, YMm_middleCoordsOf, e1, e2, e3', splitUnipotentSection_eq_submatrix_fromBlocks Q h]
  unfold superdiagonalEntry
  by_cases hn : i + 1 < n
  · rw [dif_pos hn, Matrix.sub_apply, submatrix_apply, submatrix_apply]
    by_cases c1 : i + 1 < r
    · rw [e3_lo h.le i (by omega), e3_lo h.le (i + 1) c1]
      simp [show i ≠ r - 1 by omega, show ¬ n - r ≤ i by omega, Fin.ext_iff]
    by_cases c2 : i + 1 = r
    · rw [e3_lo h.le i (by omega), e3_mid h.le (i + 1) (by omega) (by omega)]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.add_apply, firstColumnMatrix₃, of_apply]
      rw [mul_Zm_apply_zero_col Q h _ _ _ _ (by simp; omega)]
      simp only [MiddleColumnEntries, of_apply, show ¬ 1 ≤ i + 1 - r by omega, dif_neg, not_false_eq_true, if_pos (show i = r - 1 by omega),
        show ¬ n - r ≤ i by omega, if_false, show (⟨i + 1 - r, by omega⟩ : Fin (n - 2 * r)).val = 0 by simp; omega]
      simp
      rw [if_pos (by omega)]
      exact congrArg z (Fin.ext (by simp; omega))
    by_cases c3 : i + 1 < n - r
    · rw [e3_mid h.le i (by omega) (by omega), e3_mid h.le (i + 1) (by omega) c3]
      simp [show i ≠ r - 1 by omega, show ¬ n - r ≤ i by omega]
    by_cases c4 : i + 1 = n - r
    · rw [e3_mid h.le i (by omega) (by omega), e3_hi h.le (i + 1) (by omega) hn]
      simp [stackedColumnBlock, show i ≠ r - 1 by omega, show ¬ n - r ≤ i by omega]
    · rw [e3_hi h.le i (by omega) (by omega), e3_hi h.le (i + 1) (by omega) hn]
      simp only [fromBlocks_apply₂₂, show i ≠ r - 1 by omega, if_false, if_pos (show n - r ≤ i by omega),
        dif_pos (show i - (n - r) + 1 < r by omega), zero_sub]
      rw [Matrix.one_apply, if_neg (by simp [Fin.ext_iff]; omega), zero_sub]
      congr 2 <;> ext <;> simp <;> omega
  · rw [dif_neg hn, if_neg (by omega), if_pos (by omega), dif_neg (by omega)]; simp

theorem shift_sum {n r : ℕ} (hr : r ≤ n) (g : ℕ → Q.x.K) :
    ∑ i ∈ Finset.range n, (if n - r ≤ i then g (i - (n - r)) else 0) = ∑ c ∈ Finset.range r, g c := by
  rw [← Finset.sum_filter, show (Finset.range n).filter (fun i => n - r ≤ i) = Finset.Ico (n - r) n by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range,
    show n - (n - r) = r by omega]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.add_sub_cancel_left]

theorem side_sd {n r : ℕ} (h : 2 * r < n) (hr : 0 < r) (a X : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K)
    (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (zz : Fin r × Fin (n - r - 1) → Q.x.K) :
    sdM (Q.splitLocalYElement n r (middleCoordsOf Q bA) (outerCoordsOf Q h a X z bB zz)) =
      sdM (Q.splitUnipotentSection n r bA bB zz) + z ⟨r - 1, by omega⟩ - sdM (Ybr h bB) := by
  have e := superdiagonalSum_sub (Q.splitLocalYElement n r (middleCoordsOf Q bA) (outerCoordsOf Q h a X z bB zz)) (Q.splitUnipotentSection n r bA bB zz)
  rw [superdiagonalSum_eq_sum_range, Finset.sum_congr rfl fun i _ => side_pt Q h hr a X z bA bB zz i, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' (Finset.range n) (r - 1), if_pos (Finset.mem_range.2 (by omega)),
    shift_sum Q (by omega) (superdiagonalEntry (Ybr h bB)), ← superdiagonalSum_eq_sum_range] at e
  linear_combination -e

theorem sum_ite_eq_superdiagonalSum_unitriangularMatrix {r : ℕ} (b : QL.Tri r → Q.x.K) :
    (∑ p : QL.Tri r, if p.1.1.val + 1 = p.1.2.val then b p else 0) = sdM (QL.uT0 b) := by
  rw [sdM, ← Fintype.sum_prod_type' (f := fun i j : Fin r => if i.val + 1 = j.val then QL.uT0 b i j else 0),
    ← Fintype.sum_subtype_add_sum_subtype (fun q : Fin r × Fin r => q.1 < q.2)]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun q : {q : Fin r × Fin r // ¬ q.1 < q.2} => _) ?_, add_zero]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [QL.uT0, Matrix.of_apply, p.2.ne, if_false, dif_pos p.2]
  · intro q _
    rw [if_neg]; intro e; exact q.2 (Fin.lt_def.2 (by omega))

theorem superdiagonalSum_unitriangularMatrix_inv {r : ℕ} (b : QL.Tri r → Q.x.K) : sdM (QL.uT0 b)⁻¹ = - sdM (QL.uT0 b) := by
  rw [superdiagonalSum_eq_sum_range, superdiagonalSum_eq_sum_range, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => superdiagonalEntry_unitriangularMatrix_inv b i

theorem cjψ (a : Q.x.K) : conj ((Q.D.ψ a : Circle) : ℂ) = (Q.D.ψ (-a) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem mulψ (a b : Q.x.K) : ((Q.D.ψ a : Circle) : ℂ) * (Q.D.ψ b : ℂ) = (Q.D.ψ (a + b) : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem chars {n r : ℕ} (h : 2 * r < n) (hr : 0 < r) (a₁ a₂ X₁ X₂ : Matrix (Fin r) (Fin r) Q.x.K) (z₁ z₂ : Fin r → Q.x.K)
    (bA : QL.TA n r → Q.x.K) (bB₁ bB₂ : QL.UpperTriangularTailIndex n r → Q.x.K) (zz₁ zz₂ : Fin r × Fin (n - r - 1) → Q.x.K) :
    conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r (middleCoordsOf Q bA) (outerCoordsOf Q h a₁ X₁ z₁ bB₁ zz₁))) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 (outerCoordsOf Q h a₂ X₂ z₂ bB₂ zz₂)) *
        conj (Q.splitUnipotentCharacter (triInv r (lowerRightBlockCoords Q h bB₂))) * Q.splitUnipotentCharacter (triInv r (lowerRightBlockCoords Q h bB₁)) =
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r bA bB₁ zz₁)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r 0 bB₂ zz₂) *
        (Q.D.ψ (z₂ ⟨r - 1, by omega⟩ - z₁ ⟨r - 1, by omega⟩) : ℂ) := by
  rw [← middleCoordsOf_zero Q]
  have s1 := side_sd Q h hr a₁ X₁ z₁ bA bB₁ zz₁
  have s2 := side_sd Q h hr a₂ X₂ z₂ 0 bB₂ zz₂
  have t1 : (∑ p : QL.Tri r, if p.1.1.val + 1 = p.1.2.val then triInv r (lowerRightBlockCoords Q h bB₂) p else 0) = - sdM (Ybr h bB₂) := by
    rw [sum_ite_eq_superdiagonalSum_unitriangularMatrix, unitriangularMatrix_triInv, superdiagonalSum_unitriangularMatrix_inv, ← Ybr_eq]
  have t2 : (∑ p : QL.Tri r, if p.1.1.val + 1 = p.1.2.val then triInv r (lowerRightBlockCoords Q h bB₁) p else 0) = - sdM (Ybr h bB₁) := by
    rw [sum_ite_eq_superdiagonalSum_unitriangularMatrix, unitriangularMatrix_triInv, superdiagonalSum_unitriangularMatrix_inv, ← Ybr_eq]
  simp only [QS.splitSuperdiagonalCharacter, QS.splitOrbitalSuperdiagonalCharacter, QS.splitUnipotentCharacter]
  rw [t1, t2]
  change conj ((Q.D.ψ (sdM _) : Circle) : ℂ) * (Q.D.ψ (sdM _) : ℂ) * _ * _ =
    conj ((Q.D.ψ (sdM _) : Circle) : ℂ) * (Q.D.ψ (sdM _) : ℂ) * _
  rw [s1, s2, cjψ, cjψ, cjψ, mulψ, mulψ, mulψ, mulψ, mulψ]
  congr 2
  ring

end ArtinGaloisProofs.SplitUnfolding
