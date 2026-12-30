import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.VanishingProducts
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_fold (pR pI embedding_pR_eq_add_sigma_div_two embedding_pI_eq_sub_sigma_div realPart_add_delta_mul_imagPart pR_embedding_add_delta_mul pI_add_delta_mul)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem pR_eq_of_add_sigma_div_two {z : Q.x.K} {c : Q.y.K} (h : (z + Q.σ z) / 2 = Q.e.f c) : pR Q z = c :=
  Q.e.f.injective (by rw [embedding_pR_eq_add_sigma_div_two, h])

theorem componentProjection_add (x y : Q.x.K) : pR Q (x + y) = pR Q x + pR Q y :=
  pR_eq_of_add_sigma_div_two Q (by rw [map_add, map_add, embedding_pR_eq_add_sigma_div_two, embedding_pR_eq_add_sigma_div_two]; ring)

theorem realPart_sub (x y : Q.x.K) : pR Q (x - y) = pR Q x - pR Q y :=
  pR_eq_of_add_sigma_div_two Q (by rw [map_sub, map_sub, embedding_pR_eq_add_sigma_div_two, embedding_pR_eq_add_sigma_div_two]; ring)

theorem pR_embedding_mul (c : Q.y.K) (w : Q.x.K) : pR Q (Q.e.f c * w) = c * pR Q w :=
  pR_eq_of_add_sigma_div_two Q (by rw [map_mul, map_mul, fixF, embedding_pR_eq_add_sigma_div_two]; ring)

theorem realPart_zero : pR Q 0 = 0 := pR_eq_of_add_sigma_div_two Q (by simp)

theorem pR_one_eq_one : pR Q 1 = 1 := pR_eq_of_add_sigma_div_two Q (by simp)

theorem pR_delta_mul_embedding_eq_zero (c : Q.y.K) : pR Q (Q.δv * Q.e.f c) = 0 :=
  pR_eq_of_add_sigma_div_two Q (by rw [map_mul, fixF, sig_delta, map_zero]; ring)

theorem pR_finset_sum {ι : Type} (s : Finset ι) (f : ι → Q.x.K) : pR Q (∑ i ∈ s, f i) = ∑ i ∈ s, pR Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realPart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, componentProjection_add, ih]

theorem delta_mul_pI_of_pR_eq_zero (z : Q.x.K) (h : pR Q z = 0) : Q.δv * Q.e.f (pI Q z) = z := by
  have := realPart_add_delta_mul_imagPart Q z
  rw [h, map_zero, zero_add] at this
  exact this

theorem sum_fin_lt {m L : ℕ} (hLm : L ≤ m) (f : ℕ → Q.x.K) :
    ∑ s : Fin m, (if s.val < L then f s.val else 0) = ∑ i : Fin L, f i.val := by
  let g : ℕ → Q.x.K := fun s => if s < L then f s else 0
  rw [Fin.sum_univ_eq_sum_range g m]
  have h2 : ∑ i : Fin L, f i.val = ∑ s ∈ Finset.range L, g s := by
    rw [← Fin.sum_univ_eq_sum_range g L]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g, i.2]
  rw [h2]
  symm
  refine Finset.sum_subset (Finset.range_mono hLm) fun s _ hs => ?_
  simp only [Finset.mem_range, not_lt] at hs
  simp [g, show ¬ s < L by omega]

section
variable {n r j L : ℕ}

theorem low_mul_partialColumnMatrix_apply (hLr : L < r) (X : Fin (j - 1 - r) × Fin r → Q.y.K) (cc : Fin L → Q.y.K) (a b : Fin n) :
    (Low Q n r (j - 1) X * PartialColumnMatrix Q n j L cc) a b =
      if h : r ≤ a.val ∧ a.val < j - 1 ∧ b.val = j then Q.δv * Q.e.f (cX Q X cc ⟨a.val - r, by omega⟩) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let f : ℕ → Q.x.K := fun s => if hs : s < L then Q.δv * Q.e.f (X (⟨a.val - r, by omega⟩, ⟨s, by omega⟩)) *
          Q.e.f (cc ⟨s, hs⟩) else 0
    have e : ∀ t : Fin n, Low Q n r (j - 1) X a t * PartialColumnMatrix Q n j L cc t b = if t.val < L then f t.val else 0 := by
      intro t
      simp only [Low, PartialColumnMatrix, of_apply, f]
      split_ifs <;> first | (exfalso; omega) | simp | rfl
    rw [Finset.sum_congr rfl fun t _ => e t, sum_fin_lt Q (m := n) (L := L) (by omega) f]
    simp only [cX, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, i.2, dif_pos, show i.val < r by omega, map_mul]
    ring
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp only [Low, PartialColumnMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp | (exfalso; exact h ⟨by omega, by omega, by omega⟩)

theorem Yk_eq_zero_below_diagonal (yk : TYk n r (j - 1) → Q.x.K) (b' b : Fin n) (h : b.val < b'.val) : SectionLowerRowEntry Q yk b' b = 0 := by
  simp only [SectionLowerRowEntry]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | (exfalso; subst_vars; omega) | rfl

theorem Yk_diag_eq_one (yk : TYk n r (j - 1) → Q.x.K) (b : Fin n) : SectionLowerRowEntry Q yk b b = 1 := by
  simp only [SectionLowerRowEntry]
  split_ifs <;> first | (exfalso; omega) | rfl | simp_all

theorem det_Rm₂ (yk : TYk n r (j - 1) → Q.x.K) : (LowerBlockRealPart Q yk).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp only [LowerBlockRealPart, of_apply, Yk_diag_eq_one, pR_one_eq_one]
    split_ifs <;> rfl
  · intro i c hci
    have hci' : c.val < i.val := hci
    simp only [LowerBlockRealPart, of_apply]
    rw [Yk_eq_zero_below_diagonal Q yk i c hci', realPart_zero]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; subst_vars; omega)

theorem vecMul_wv_Rm_eq_bet (yk : TYk n r (j - 1) → Q.x.K) : Matrix.vecMul (wv Q yk) (LowerBlockRealPart Q yk) = deltaRowRealPart Q yk := by
  rw [wv, Matrix.vecMul_vecMul, Matrix.adjugate_mul, det_Rm₂, one_smul, Matrix.vecMul_one]

variable (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
  (cc : Fin L → Q.y.K)

theorem correctedSectionMatrix_eq : CorrectedSectionMatrix Q X yd yk cc = SectionSubLowerPart Q X yd yk - (Low Q n r (j - 1) X * PartialColumnMatrix Q n j L cc) * SectionSubLowerPart Q X yd yk -
    IwasawaCorrectionMatrix Q X cc yk * SectionSubLowerPart Q X yd yk := by
  unfold CorrectedSectionMatrix
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (IwasawaCorrectionMatrix Q X cc yk),
    Nm_mul_low, Matrix.zero_mul, sub_zero, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
  try abel

theorem correctedSectionMatrix_apply (hLr : L < r) (hjn : j < n) (a b : Fin n) (h1 : r ≤ a.val) (h2 : a.val < j - 1) :
    CorrectedSectionMatrix Q X yd yk cc a b = SectionSubLowerPart Q X yd yk a b - Q.δv * Q.e.f (cX Q X cc ⟨a.val - r, by omega⟩) * SectionSubLowerPart Q X yd yk ⟨j, hjn⟩ b -
      ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b := by
  rw [correctedSectionMatrix_eq, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply (M := IwasawaCorrectionMatrix Q X cc yk), Matrix.mul_apply,
    Finset.sum_eq_single (⟨j, hjn⟩ : Fin n)]
  · rw [low_mul_partialColumnMatrix_apply Q hLr, dif_pos ⟨h1, h2, rfl⟩]
  · intro t _ ht
    have : t.val ≠ j := fun e => ht (Fin.ext e)
    rw [low_mul_partialColumnMatrix_apply Q hLr, dif_neg (by omega), zero_mul]
  · simp

theorem Yh_apply_eq_Yf_outside_middle_rows (hLr : L < r) (a b : Fin n) (h : ¬ (r ≤ a.val ∧ a.val < j - 1)) :
    CorrectedSectionMatrix Q X yd yk cc a b = SectionSubLowerPart Q X yd yk a b := by
  rw [correctedSectionMatrix_eq, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply (M := IwasawaCorrectionMatrix Q X cc yk), Matrix.mul_apply]
  have e1 : ∑ t, (Low Q n r (j - 1) X * PartialColumnMatrix Q n j L cc) a t * SectionSubLowerPart Q X yd yk t b = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [low_mul_partialColumnMatrix_apply Q hLr, dif_neg (by omega), zero_mul]
  have e2 : ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b = 0 :=
    Finset.sum_eq_zero fun t _ => by simp only [IwasawaCorrectionMatrix, of_apply]; rw [dif_neg (by omega), zero_mul]
  rw [e1, e2, sub_zero, sub_zero]

end
end ArtinGaloisProofs.LeftColumnCoordinates
