import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.BigCellCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

theorem upperTriangularBlocks_mul (a a' : Matrix (Fin r) (Fin r) Q.x.K) (P P' : Matrix (Fin r) (Fin M) Q.x.K)
    (R R' : Matrix (Fin r) (Fin r) Q.x.K) (A A' : Matrix (Fin M) (Fin M) Q.x.K) (B B' : Matrix (Fin M) (Fin r) Q.x.K)
    (D D' : Matrix (Fin r) (Fin r) Q.x.K) :
    ut Q a P R A B D * ut Q a' P' R' A' B' D' =
      ut Q (a * a') (a * P' + P * A') (a * R' + (P * B' + R * D')) (A * A') (A * B' + B * D') (D * D') := by
  simp only [ut, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  rw [fromCols_mul_fromBlocks, mul_fromCols]
  refine Matrix.ext fun i j => ?_
  rcases j with j | j <;> simp

theorem W1_cast (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) (i : Fin r) (j : Fin M) :
    W1 Q z Z i j = BigCellTopRowEntry Q z Z i j.val := rfl

theorem ul_eq_big_ut (h : n = r + (M + r)) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.ul n a = big Q h (ut Q a 0 0 1 0 1) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := (eI h).surjective i
  obtain ⟨j, rfl⟩ := (eI h).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [QL.ul, big, ut, eI1, eI2, eI3, Matrix.one_apply, Fin.ext_iff, Fin.lt_def, i.isLt, j.isLt] <;> omega

theorem nUp_big (h : n = r + (M + r)) (hM : 0 < M) (z : Fin r → Q.x.K) :
    Q.nUp n r r z = big Q h (ut Q 1 (W1 (n := n) Q z 0) (W2 (n := n) (M := M) Q z 0) 1 0 1) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := (eI h).surjective i
  obtain ⟨j, rfl⟩ := (eI h).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [QL.nUp, big, ut, W1, W2, BigCellTopRowEntry, eI1, eI2, eI3, Matrix.one_apply, Fin.ext_iff, i.isLt, j.isLt]
  all_goals (try simp only [Fin.lt_def, eI1, eI2, eI3] at *)
  all_goals (try omega)
  all_goals (try (exfalso; omega))
  all_goals (try (split_ifs <;> first | rfl | omega | (exfalso; omega) | simp_all))
  all_goals (try (exfalso; omega))

theorem uR_eq_big_ut (h : n = r + (M + r)) (hM : 0 < M) (bA : TA n r → Q.y.K) (bB : UpperTriangularTailIndex n r → Q.x.K)
    (Z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Q.uR n r bA bB Z = big Q h (ut Q 1 (W1 Q 0 Z) (W2 (M := M) Q 0 Z) (MiddleUnitriangularBlock₂ Q fun q => bA ((eTA h).symm q))
      (MiddleRightBlock Q fun q => bB (bottomTriangleMiddleRightIndex h (Sum.inr q))) (Q.uK fun q => bB (bottomTriangleMiddleRightIndex h (Sum.inl q)))) := by
  have hnr : n - 2 * r = M := by omega
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := (eI h).surjective i
  obtain ⟨j, rfl⟩ := (eI h).surjective j
  simp only [QL.uR, Matrix.of_apply, (eI h).injective.eq_iff, big, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [ut, W1, W2, BigCellTopRowEntry, MiddleUnitriangularBlock₂, MiddleRightBlock, QL.unipotentQuotientRepresentative, QL.uK, eI1, eI2, eI3, Matrix.one_apply, Fin.ext_iff, hnr, i.isLt, j.isLt]
  all_goals (try simp only [Fin.lt_def, eI1, eI2, eI3] at *)
  all_goals (try omega)
  all_goals (try (exfalso; omega))
  all_goals (try (split_ifs <;> first | rfl | omega | (exfalso; omega) | simp_all))
  all_goals (try (exfalso; omega))

theorem yU_cel_eq_big_ut (h : n = r + (M + r)) (hM : 0 < M) (w : BigCellVariables Q n r M) :
    Q.yU n r (cell₃ Q h hM w).1 (cell₃ Q h hM w).2 =
      big Q h (ut Q 1 (W1 Q w.2.2.1 w.2.2.2) (W2 (M := M) Q w.2.2.1 w.2.2.2) (MiddleUnitriangularBlock₂ Q w.1) (MiddleRightBlock Q w.2.1) 1) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := (eI h).surjective i
  obtain ⟨j, rfl⟩ := (eI h).surjective j
  simp only [QL.yU, Matrix.of_apply, (eI h).injective.eq_iff, big, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [ut, W1, W2, BigCellTopRowEntry, MiddleUnitriangularBlock₂, MiddleRightBlock, QL.unipotentQuotientRepresentative, cell₃, eYM, middleRightTopRightIndex, eI1, eI2, eI3, Matrix.one_apply, Fin.ext_iff, i.isLt, j.isLt]
  all_goals (try simp only [Fin.lt_def, eI1, eI2, eI3] at *)
  all_goals (try omega)
  all_goals (try (exfalso; omega))
  all_goals (try (split_ifs <;> first | rfl | omega | (exfalso; omega) | simp_all))
  all_goals (try (exfalso; omega))

def sd {m : ℕ} (X : Matrix (Fin m) (Fin m) Q.x.K) : Q.x.K :=
  ∑ i, ∑ j, if i.val + 1 = j.val then X i j else 0

theorem superdiagonalCharacter_eq_psi_superdiagonalSum {m : ℕ} (X : Matrix (Fin m) (Fin m) Q.x.K) : Q.inertSuperdiagonalCharacter X = (Q.Dx.ψ (sd Q X) : ℂ) := rfl

theorem sd_big (h : n = r + (M + r)) (hM : 0 < M) (a P1 P2 A B D) :
    sd Q (big Q h (ut Q a P1 P2 A B D)) = sd Q a + (∑ i : Fin r, ∑ j : Fin M, if i.val + 1 = r + j.val then P1 i j else 0) +
      sd Q A + (∑ i : Fin M, ∑ j : Fin r, if i.val + 1 = M + j.val then B i j else 0) + sd Q D := by
  rw [sd, ← (eI h).sum_comp]
  simp only [← (eI h).sum_comp (fun j => if _ = Fin.val j then _ else _), big, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, Fintype.sum_sum_type, eI1, eI2, eI3, ut, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, Matrix.zero_apply, ite_self,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib, sd]
  have z1 : ∀ (i : Fin r) (j : Fin r), ¬ i.val + 1 = r + (M + j.val) := fun i j => by omega
  simp only [z1, if_false, Finset.sum_const_zero, add_zero]
  have e2 : ∀ (i j : Fin M), (r + i.val + 1 = r + j.val) = (i.val + 1 = j.val) := fun i j => propext (by omega)
  have e3 : ∀ (i : Fin M) (j : Fin r), (r + i.val + 1 = r + (M + j.val)) = (i.val + 1 = M + j.val) :=
    fun i j => propext (by omega)
  have e4 : ∀ (i j : Fin r), (r + (M + i.val) + 1 = r + (M + j.val)) = (i.val + 1 = j.val) :=
    fun i j => propext (by omega)
  simp only [e2, e3, e4]
  abel

theorem sd_one (m : ℕ) : sd Q (1 : Matrix (Fin m) (Fin m) Q.x.K) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with e
  · rw [Matrix.one_apply_ne]; intro e'; rw [e'] at e; omega
  · rfl

def topRowShift (M : ℕ) (a Dd : Matrix (Fin r) (Fin r) Q.x.K) (p : Fin r × Fin (n - r - 1)) : Q.x.K :=
  if hc : M ≤ p.2.val + 1 ∧ p.2.val + 1 - M < r then
    (-(2 * Q.δv))⁻¹ * (a⁻¹ * Dd) p.1 ⟨p.2.val + 1 - M, hc.2⟩ else 0

def topRowSubstitution (M : ℕ) (a : Q.x.G r) (Dd : Matrix (Fin r) (Fin r) Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K)
    (p : Fin r × Fin (n - r - 1)) : Q.x.K :=
  ((a⁻¹).val *ᵥ fun i => Z (i, p.2)) p.1 + topRowShift Q M a.val Dd p

def aE (a : Matrix (Fin r) (Fin r) Q.x.K) (d : Tri r → Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K :=
  -(2 * Q.δv) • ((Q.entrywiseConjugate (Q.uK d))⁻¹ * a)

theorem W_sub (h : n = r + (M + r)) (a : Q.x.G r) (Dd : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K)
    (Z : Fin r × Fin (n - r - 1) → Q.x.K) (i : Fin r) (c : ℕ) (hc : c < M + r) (hM : 0 < M) :
    BigCellTopRowEntry Q z (topRowSubstitution Q M a Dd Z) i c = BigCellTopRowEntry (n := n) Q z 0 i c +
      ∑ l, (a⁻¹).val i l * BigCellTopRowEntry Q 0 Z l c +
      (if hd : M ≤ c then (-(2 * Q.δv))⁻¹ * (a.val⁻¹ * Dd) i ⟨c - M, by omega⟩ else 0) := by
  unfold BigCellTopRowEntry
  by_cases h0 : c = 0
  · simp [h0, show ¬ M ≤ 0 by omega]
  · have h1 : c - 1 < n - r - 1 := by omega
    simp only [h0, if_false, dif_pos h1, Pi.zero_apply, zero_add, topRowSubstitution, Matrix.mulVec, dotProduct]
    congr 1
    simp only [topRowShift]
    by_cases hd : M ≤ c
    · rw [dif_pos hd, dif_pos ⟨by omega, by omega⟩]
      congr 2
      exact congrArg _ (Fin.ext (show c - 1 + 1 - M = c - M by omega))
    · rw [dif_neg hd, dif_neg (by omega)]

theorem orbit_pt (h : n = r + (M + r)) (hM : 0 < M) (a : Q.x.G r) (p : OrbitVariables Q n r) :
    Q.act (Q.act (Q.sX n r (Q.eR n r)) (Q.uR n r p.2.1 p.2.2.1 p.2.2.2 * Q.ul n a.val)) (Q.nUp n r r p.1) =
      Q.act (Q.s0 n r) (Q.ul n (aE Q a.val (sh Q h p).1) *
        Q.yU n r (cell₃ Q h hM ((sh Q h p).2.1, (sh Q h p).2.2.1, p.1, topRowSubstitution Q M a (Q.uK (sh Q h p).1) p.2.2.2)).1
          (cell₃ Q h hM ((sh Q h p).2.1, (sh Q h p).2.2.1, p.1, topRowSubstitution Q M a (Q.uK (sh Q h p).1) p.2.2.2)).2) := by
  rw [← act_mul, uR_eq_big_ut Q h hM, ul_eq_big_ut Q h, nUp_big Q h hM, ← big_mul, ← big_mul, upperTriangularBlocks_mul, upperTriangularBlocks_mul,
    act_cell Q h _ _ _ _ _ _ (by simp only [Matrix.mul_one, det_uK_eq_one]), yU_cel_eq_big_ut Q h hM, ul_eq_big_ut Q h, ← big_mul, upperTriangularBlocks_mul]
  congr 2
  simp only [sh, aE, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_assoc]
  have hai : a.val * (a⁻¹).val = 1 := a.mul_inv
  have hinv : a.val⁻¹ = (a⁻¹).val := (Matrix.coe_units_inv a).symm
  congr 1
  · congr 2
    refine Matrix.ext fun i j => ?_
    have e : ∀ l, W1 Q p.1 (topRowSubstitution Q M a (Q.uK fun q => p.2.2.1 (bottomTriangleMiddleRightIndex h (Sum.inl q))) p.2.2.2) l j =
        W1 (n := n) (M := M) Q p.1 0 l j + ((a⁻¹).val * W1 Q 0 p.2.2.2 : Matrix (Fin r) (Fin M) Q.x.K) l j := by
      intro l
      rw [W1_cast, W_sub Q h a _ _ _ l j.val (by omega) hM, dif_neg (by omega), add_zero, Matrix.mul_apply]
      rfl
    have e' : W1 Q p.1 (topRowSubstitution Q M a (Q.uK fun q => p.2.2.1 (bottomTriangleMiddleRightIndex h (Sum.inl q))) p.2.2.2) =
        W1 (n := n) (M := M) Q p.1 0 + (a⁻¹).val * W1 Q 0 p.2.2.2 := Matrix.ext fun l j' => by
      rw [Matrix.add_apply, W1_cast, W_sub Q h a _ _ _ l j'.val (by omega) hM, dif_neg (by omega), add_zero,
        Matrix.mul_apply]
      rfl
    rw [e', Matrix.mul_add, ← Matrix.mul_assoc, hai, Matrix.one_mul]
  · congr 2
    have e' : (W2 Q p.1 (topRowSubstitution Q M a (Q.uK fun q => p.2.2.1 (bottomTriangleMiddleRightIndex h (Sum.inl q))) p.2.2.2) : Matrix (Fin r) (Fin r) Q.x.K) =
        W2 (n := n) (M := M) Q p.1 0 + (a⁻¹).val * W2 (M := M) Q 0 p.2.2.2 +
          (-(2 * Q.δv))⁻¹ • ((a⁻¹).val * Q.uK fun q => p.2.2.1 (bottomTriangleMiddleRightIndex h (Sum.inl q))) := Matrix.ext fun l j' => by
      show BigCellTopRowEntry Q _ _ l (M + j'.val) = _
      rw [W_sub Q h a _ _ _ l (M + j'.val) (by omega) hM, dif_pos (by omega), hinv]
      simp [Matrix.mul_apply, W2, Matrix.smul_apply]
    rw [e', Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, hai, Matrix.one_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hai, Matrix.one_mul]

theorem orbit_chr (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) (a : Q.x.G r) (p : OrbitVariables Q n r) :
    conj (Q.inertSuperdiagonalCharacter (Q.uR n r p.2.1 p.2.2.1 p.2.2.2)) * (Q.Dx.ψ (-(p.1 ⟨r - 1, by omega⟩)) : ℂ) =
      conj (Q.inertSuperdiagonalCharacter (Q.uK (sh Q h p).1)) *
        conj (Q.inertSuperdiagonalCharacter (Q.yU n r
          (cell₃ Q h hM ((sh Q h p).2.1, (sh Q h p).2.2.1, p.1, topRowSubstitution Q M a (Q.uK (sh Q h p).1) p.2.2.2)).1
          (cell₃ Q h hM ((sh Q h p).2.1, (sh Q h p).2.2.1, p.1, topRowSubstitution Q M a (Q.uK (sh Q h p).1) p.2.2.2)).2)) := by
  rw [uR_eq_big_ut Q h hM, yU_cel_eq_big_ut Q h hM, superdiagonalCharacter_eq_psi_superdiagonalSum, superdiagonalCharacter_eq_psi_superdiagonalSum, superdiagonalCharacter_eq_psi_superdiagonalSum, sd_big Q h hM, sd_big Q h hM]
  simp only [sd_one]
  have e : ∀ (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K),
      (∑ i : Fin r, ∑ j : Fin M, if i.val + 1 = r + j.val then W1 Q z Z i j else 0) = z ⟨r - 1, by omega⟩ := by
    intro z Z
    rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r), Finset.sum_eq_single (⟨0, hM⟩ : Fin M)]
    · simp [W1, BigCellTopRowEntry, show r - 1 + 1 = r by omega]
    · intro j _ hj
      rw [if_neg]
      intro e; exact hj (Fin.ext (by simp at e ⊢; omega))
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      intro e; exact hi (Fin.ext (by simp; omega))
    · simp
  rw [e, e]
  simp only [sh, Pi.zero_apply, zero_add, add_zero]
  rw [← Complex.conj_conj (Q.Dx.ψ (-(p.1 ⟨r - 1, by omega⟩)) : ℂ), ← map_mul, ← map_mul,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  congr 1
  rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  abel

end ArtinGaloisProofs.InertUnfolding₂
