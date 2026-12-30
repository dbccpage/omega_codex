import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.DerivationBaseChange
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.NormStandardForm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

section
variable {S : Type} [NormedCommRing S] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
theorem matrixNorm_nonneg₅ (X : Matrix a b S) : 0 ≤ nm X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem nm_add (X Y : Matrix a b S) : nm (X + Y) ≤ nm X + nm Y := by
  unfold nm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_add_le _ _
theorem matrixNorm_sub_le (X Y : Matrix a b S) : nm (X - Y) ≤ nm X + nm Y := by
  unfold nm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_sub_le _ _
theorem matrixNorm_mul_le₄ (X : Matrix a b S) (Y : Matrix b c S) : nm (X * Y) ≤ nm X * nm Y := by
  calc nm (X * Y) = ∑ i, ∑ k, ‖(X * Y) i k‖ := rfl
    _ ≤ ∑ i, ∑ k, ∑ j, ‖X i j‖ * ‖Y j k‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le _ _)
    _ = ∑ i, ∑ j, ‖X i j‖ * ∑ k, ‖Y j k‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, ‖X i j‖ * nm Y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_norm_row_le_nm Y j) (norm_nonneg _)
    _ = nm X * nm Y := by
        simp only [nm, Finset.sum_mul]
theorem nm_smul (t : S) (X : Matrix a b S) : nm (t • X) ≤ ‖t‖ * nm X := by
  unfold nm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact norm_mul_le _ _
theorem matrixNorm_transpose (X : Matrix a b S) : nm Xᵀ = nm X := by
  unfold nm
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm
theorem norm_entry_le_matrixNorm₂ (X : Matrix a b S) (i j) : ‖X i j‖ ≤ nm X :=
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (sum_norm_row_le_nm X i)
theorem eq_zero_of_nm_eq_zero {X : Matrix a b S} : nm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have := norm_entry_le_matrixNorm₂ X i j
    rw [h] at this
    simpa using norm_le_zero_iff.mp this
  · rintro rfl
    simp [nm]
theorem continuous_matrixNorm₃ : Continuous (nm : Matrix a b S → ℝ) := by
  unfold nm
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (continuous_id.matrix_elem i j).norm
theorem norm_mulVec_le (X : Matrix a b S) (v : b → S) : ‖X *ᵥ v‖ ≤ nm X * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matrixNorm_nonneg₅ X) (norm_nonneg v))).2 fun i => ?_
  calc ‖(X *ᵥ v) i‖ = ‖∑ j, X i j * v j‖ := rfl
    _ ≤ ∑ j, ‖X i j‖ * ‖v‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))
    _ = (∑ j, ‖X i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ nm X * ‖v‖ := mul_le_mul_of_nonneg_right (sum_norm_row_le_nm X i) (norm_nonneg v)
theorem norm_ev_le [NormOneClass S] (w : Ten S J n) (T : Mat S n) :
    ‖ev w T‖ ≤ ‖w‖ * nm T ^ Fintype.card J := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg w) (pow_nonneg (matrixNorm_nonneg₅ T) _))).2 fun I => ?_
  have hcol : ∀ j : Fin n, ∑ k, ‖T k j‖ ≤ nm T := fun j => by
    have := sum_norm_row_le_nm Tᵀ j
    rwa [matrixNorm_transpose] at this
  calc ‖ev w T I‖ ≤ ∑ i : J → Fin n, ‖w‖ * ∏ s, ‖T (i s) (I s)‖ := by
        unfold ev
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm w i)
          (Finset.norm_prod_le _ _) (norm_nonneg _) (norm_nonneg _))
    _ = ‖w‖ * ∏ s : J, ∑ k, ‖T k (I s)‖ := by
        rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ ‖w‖ * nm T ^ Fintype.card J := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
        rw [← Finset.card_univ, ← Finset.prod_const]
        gcongr with s hs
        exact hcol (I s)
end
theorem matrixNorm_complexify (T : Mat ℝ n) : nm (cx T) = nm T := by
  simp [nm, cx, Complex.norm_real]
theorem complexifyMatrix_mul₂ (T T' : Mat ℝ n) : cx (T * T') = cx T * cx T' :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem complexifyMatrix_inv (T : Mat ℝ n) : cx T⁻¹ = (cx T)⁻¹ :=
  matrix_inv_map_fieldHom Complex.ofRealHom T
theorem qr_mul (T T' : Mat ℚ n) : qr (T * T') = qr T * qr T' :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem qr_inv (T : Mat ℚ n) : qr T⁻¹ = (qr T)⁻¹ :=
  matrix_inv_map_fieldHom (Rat.castHom ℝ) T
theorem matrixNorm_inv_sub_one_le {S : Type} [NormedField S] {T : Mat S n} (h : nm (T - 1) ≤ 1 / 2) :
    IsUnit T ∧ nm (T⁻¹ - 1) ≤ 2 * nm (T - 1) := by
  have hdet : IsUnit T.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hE : (T - 1) *ᵥ v = -v := by
      rw [Matrix.sub_mulVec, hTv, Matrix.one_mulVec, zero_sub]
    have h1 := norm_mulVec_le (T - 1) v
    rw [hE, norm_neg] at h1
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith [mul_le_mul_of_nonneg_right h hvpos.le]
  refine ⟨(Matrix.isUnit_iff_isUnit_det T).2 hdet, ?_⟩
  have key : T⁻¹ - 1 = -(T - 1) - (T⁻¹ - 1) * (T - 1) := by
    simp only [sub_mul, mul_sub, Matrix.nonsing_inv_mul _ hdet, mul_one, one_mul]
    abel
  have h2 : nm (T⁻¹ - 1) ≤ nm (T - 1) + nm (T⁻¹ - 1) * nm (T - 1) := by
    calc nm (T⁻¹ - 1) = nm (-(T - 1) - (T⁻¹ - 1) * (T - 1)) := by rw [← key]
      _ ≤ nm (-(T - 1)) + nm ((T⁻¹ - 1) * (T - 1)) := matrixNorm_sub_le _ _
      _ ≤ nm (T - 1) + nm (T⁻¹ - 1) * nm (T - 1) := by
          rw [matrixNorm_neg]
          linarith [matrixNorm_mul_le₄ (T⁻¹ - 1) (T - 1)]
  have h3 := matrixNorm_nonneg₅ (T⁻¹ - 1)
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h)]

section
variable {R S : Type} [CommRing R] [CommRing S] {T T' X Y : Mat S (g + g)}
theorem symplecticForm_mul_self : StandardAlternatingMatrix₂ S g * StandardAlternatingMatrix₂ S g = -1 := by
  have h : (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) S) *
      fromBlocks 0 1 (-1) 0 = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    simp
  simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_mul_equiv, h]
  ext i j
  simp [Matrix.one_apply]
theorem symplecticForm_transpose : (StandardAlternatingMatrix₂ S g)ᵀ = -StandardAlternatingMatrix₂ S g := by
  have h : (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) S)ᵀ =
      -fromBlocks 0 1 (-1) 0 := by
    rw [fromBlocks_transpose, fromBlocks_neg]
    simp
  simp only [StandardAlternatingMatrix₂, transpose_reindex, h]
  ext i j
  simp [reindex_apply]
theorem symplecticForm_map (f : R →+* S) : (StandardAlternatingMatrix₂ R g).map f = StandardAlternatingMatrix₂ S g := by
  ext i j
  simp only [StandardAlternatingMatrix₂, Matrix.map_apply, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
theorem isSymplectic_one : IsSymplecticMatrix (1 : Mat S (g + g)) := by
  unfold IsSymplecticMatrix
  simp
theorem isSymplectic_symplecticForm : IsSymplecticMatrix (StandardAlternatingMatrix₂ S g) := by
  unfold IsSymplecticMatrix
  rw [symplecticForm_transpose, neg_mul, symplecticForm_mul_self]
  simp
theorem IsSymplecticMatrix.mul (h : IsSymplecticMatrix T) (h' : IsSymplecticMatrix T') : IsSymplecticMatrix (T * T') := by
  unfold IsSymplecticMatrix at h h' ⊢
  rw [transpose_mul, show T'ᵀ * Tᵀ * StandardAlternatingMatrix₂ S g * (T * T') = T'ᵀ * (Tᵀ * StandardAlternatingMatrix₂ S g * T) * T' by
    simp only [Matrix.mul_assoc], h, h']
theorem neg_form_mul_transpose_mul_form_mul_eq_one (h : IsSymplecticMatrix T) : -(StandardAlternatingMatrix₂ S g * Tᵀ * StandardAlternatingMatrix₂ S g) * T = 1 := by
  have h0 : Tᵀ * StandardAlternatingMatrix₂ S g * T = StandardAlternatingMatrix₂ S g := h
  have e1 : StandardAlternatingMatrix₂ S g * Tᵀ * StandardAlternatingMatrix₂ S g * T = StandardAlternatingMatrix₂ S g * (Tᵀ * StandardAlternatingMatrix₂ S g * T) := by
    simp only [Matrix.mul_assoc]
  rw [neg_mul, e1, h0, symplecticForm_mul_self, neg_neg]
theorem IsSymplecticMatrix.isUnit (h : IsSymplecticMatrix T) : IsUnit T :=
  (Matrix.isUnit_iff_isUnit_det T).2 (Matrix.isUnit_det_of_left_inverse (neg_form_mul_transpose_mul_form_mul_eq_one h))
theorem IsSymplecticMatrix.inv_eq (h : IsSymplecticMatrix T) : T⁻¹ = -(StandardAlternatingMatrix₂ S g * Tᵀ * StandardAlternatingMatrix₂ S g) :=
  Matrix.inv_eq_left_inv (neg_form_mul_transpose_mul_form_mul_eq_one h)
theorem IsSymplecticMatrix.inv (h : IsSymplecticMatrix T) : IsSymplecticMatrix T⁻¹ := by
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 h.isUnit
  have h0 : Tᵀ * StandardAlternatingMatrix₂ S g * T = StandardAlternatingMatrix₂ S g := h
  show (T⁻¹)ᵀ * StandardAlternatingMatrix₂ S g * T⁻¹ = StandardAlternatingMatrix₂ S g
  calc (T⁻¹)ᵀ * StandardAlternatingMatrix₂ S g * T⁻¹ = (T⁻¹)ᵀ * (Tᵀ * StandardAlternatingMatrix₂ S g * T) * T⁻¹ := by rw [h0]
    _ = (T * T⁻¹)ᵀ * StandardAlternatingMatrix₂ S g * (T * T⁻¹) := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = StandardAlternatingMatrix₂ S g := by
        rw [Matrix.mul_nonsing_inv _ hd]
        simp
theorem IsSymplecticMatrix.transpose (h : IsSymplecticMatrix T) : IsSymplecticMatrix Tᵀ := by
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 h.isUnit
  have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  rw [h.inv_eq] at h1
  show Tᵀᵀ * StandardAlternatingMatrix₂ S g * Tᵀ = StandardAlternatingMatrix₂ S g
  calc Tᵀᵀ * StandardAlternatingMatrix₂ S g * Tᵀ = (T * -(StandardAlternatingMatrix₂ S g * Tᵀ * StandardAlternatingMatrix₂ S g)) * StandardAlternatingMatrix₂ S g := by
        simp only [transpose_transpose, mul_neg, neg_mul, Matrix.mul_assoc, symplecticForm_mul_self, mul_one,
          neg_neg]
    _ = StandardAlternatingMatrix₂ S g := by rw [h1, one_mul]
theorem IsSymplecticMatrix.map {T : Mat R (g + g)} (h : IsSymplecticMatrix T) (f : R →+* S) : IsSymplecticMatrix (T.map f) := by
  have h0 : Tᵀ * StandardAlternatingMatrix₂ R g * T = StandardAlternatingMatrix₂ R g := h
  show (T.map f)ᵀ * StandardAlternatingMatrix₂ S g * T.map f = StandardAlternatingMatrix₂ S g
  have e : (T.map f)ᵀ * (StandardAlternatingMatrix₂ R g).map f * T.map f = (Tᵀ * StandardAlternatingMatrix₂ R g * T).map f := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rw [← symplecticForm_map f, e, h0]
theorem IsInSymplecticLieAlgebra.map {X : Mat R (g + g)} (h : IsInSymplecticLieAlgebra X) (f : R →+* S) : IsInSymplecticLieAlgebra (X.map f) := by
  have h2 : f.mapMatrix (Xᵀ * StandardAlternatingMatrix₂ R g + StandardAlternatingMatrix₂ R g * X) = 0 := by
    rw [show Xᵀ * StandardAlternatingMatrix₂ R g + StandardAlternatingMatrix₂ R g * X = 0 from h, map_zero]
  simp only [map_add, map_mul, RingHom.mapMatrix_apply, symplecticForm_map, Matrix.transpose_map] at h2
  exact h2
theorem IsInSymplecticLieAlgebra.conj (h : IsInSymplecticLieAlgebra X) (hT : IsSymplecticMatrix T) : IsInSymplecticLieAlgebra (T * X * T⁻¹) := by
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT.isUnit
  have h0 : Tᵀ * StandardAlternatingMatrix₂ S g * T = StandardAlternatingMatrix₂ S g := hT
  have h0' : (T⁻¹)ᵀ * StandardAlternatingMatrix₂ S g * T⁻¹ = StandardAlternatingMatrix₂ S g := hT.inv
  have hA : Tᵀ * StandardAlternatingMatrix₂ S g = StandardAlternatingMatrix₂ S g * T⁻¹ := by
    have := congrArg (· * T⁻¹) h0
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one] at this
    exact this
  have hB : (T⁻¹)ᵀ * StandardAlternatingMatrix₂ S g = StandardAlternatingMatrix₂ S g * T := by
    have := congrArg (· * T) h0'
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one] at this
    exact this
  have hX : Xᵀ * StandardAlternatingMatrix₂ S g = -(StandardAlternatingMatrix₂ S g * X) := eq_neg_of_add_eq_zero_left h
  have hX' : ∀ Z : Mat S (g + g), Xᵀ * (StandardAlternatingMatrix₂ S g * Z) = -(StandardAlternatingMatrix₂ S g * (X * Z)) := fun Z => by
    rw [← Matrix.mul_assoc Xᵀ (StandardAlternatingMatrix₂ S g) Z, hX, neg_mul, Matrix.mul_assoc (StandardAlternatingMatrix₂ S g) X Z]
  have hB' : ∀ Z : Mat S (g + g), (T⁻¹)ᵀ * (StandardAlternatingMatrix₂ S g * Z) = StandardAlternatingMatrix₂ S g * (T * Z) := fun Z => by
    rw [← Matrix.mul_assoc (T⁻¹)ᵀ (StandardAlternatingMatrix₂ S g) Z, hB, Matrix.mul_assoc]
  show (T * X * T⁻¹)ᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * (T * X * T⁻¹) = 0
  rw [transpose_mul, transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [hA, hX', mul_neg, hB', neg_add_cancel]
theorem IsInSymplecticLieAlgebra.transpose (h : IsInSymplecticLieAlgebra X) : IsInSymplecticLieAlgebra Xᵀ := by
  have hX : Xᵀ * StandardAlternatingMatrix₂ S g = -(StandardAlternatingMatrix₂ S g * X) := eq_neg_of_add_eq_zero_left h
  have e : StandardAlternatingMatrix₂ S g * Xᵀ = -(X * StandardAlternatingMatrix₂ S g) := by
    calc StandardAlternatingMatrix₂ S g * Xᵀ = -(StandardAlternatingMatrix₂ S g * (Xᵀ * StandardAlternatingMatrix₂ S g) * StandardAlternatingMatrix₂ S g) := by
          simp only [Matrix.mul_assoc, symplecticForm_mul_self, mul_neg, mul_one, neg_neg]
      _ = -(X * StandardAlternatingMatrix₂ S g) := by
          rw [hX]
          simp only [mul_neg, neg_mul, neg_neg, ← Matrix.mul_assoc, symplecticForm_mul_self, neg_one_mul, one_mul]
  show Xᵀᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * Xᵀ = 0
  rw [transpose_transpose, e, add_neg_cancel]
theorem IsInSymplecticLieAlgebra.lie (h : IsInSymplecticLieAlgebra X) (h' : IsInSymplecticLieAlgebra Y) : IsInSymplecticLieAlgebra (X * Y - Y * X) := by
  have hX : Xᵀ * StandardAlternatingMatrix₂ S g = -(StandardAlternatingMatrix₂ S g * X) := eq_neg_of_add_eq_zero_left h
  have hY : Yᵀ * StandardAlternatingMatrix₂ S g = -(StandardAlternatingMatrix₂ S g * Y) := eq_neg_of_add_eq_zero_left h'
  show (X * Y - Y * X)ᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * (X * Y - Y * X) = 0
  rw [transpose_sub, transpose_mul, transpose_mul]
  simp only [sub_mul, mul_sub, Matrix.mul_assoc]
  rw [hX, hY]
  simp only [mul_neg, ← Matrix.mul_assoc, hX, hY, neg_mul, neg_neg]
  abel
theorem ev_map (f : R →+* S) (w : Ten R J n) (T : Mat R n) :
    (fun i => f (ev w T i)) = ev (fun i => f (w i)) (T.map f) := by
  funext I
  simp [ev, map_sum, map_prod, map_mul]
theorem der_map (f : R →+* S) (w : Ten R J n) (T : Mat R n) :
    (fun i => f (der T w i)) = der (T.map f) fun i => f (w i) := by
  funext I
  simp [der, map_sum, map_mul]
theorem ev_smul_right (w : Ten S J n) (t : S) (T : Mat S n) :
    ev w (t • T) = t ^ Fintype.card J • ev w T := by
  funext I
  simp only [ev, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem exists_evLin (T : Mat S n) : ∃ L : Ten S J n →ₗ[S] Ten S J n, ∀ w, L w = ev w T :=
  ⟨{ toFun := fun w => ev w T
     map_add' := fun w w' => by
       funext I
       simp only [ev, Pi.add_apply, add_mul, Finset.sum_add_distrib]
     map_smul' := fun t w => by
       funext I
       simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] },
    fun w => rfl⟩
theorem exists_derLin : ∃ L : Mat S n →ₗ[S] Ten S J n →ₗ[S] Ten S J n, ∀ X w, L X w = der X w :=
  ⟨LinearMap.mk₂ S (fun X w => der X w)
    (fun X Y w => by
      funext I
      simp only [der, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun t X w => by
      funext I
      simp only [der, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun X w w' => by
      funext I
      simp only [der, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun t X w => by
      funext I
      simp only [der, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]),
    fun X w => rfl⟩
end
theorem IsSymplecticMatrix.matrixNorm_inv_of_isSymplectic {S : Type} [NormedField S] {T : Mat S (g + g)} (h : IsSymplecticMatrix T) :
    nm T⁻¹ = nm T := by
  rw [h.inv_eq, matrixNorm_neg, matrixNorm_mul_symplecticForm, matrixNorm_symplecticForm_mul, matrixNorm_transpose]
theorem IsSymplecticMatrix.one_le_matrixNorm_of_isSymplectic {S : Type} [NormedField S] {T : Mat S (g + g)} (h : IsSymplecticMatrix T) (hg : 0 < g) :
    1 ≤ nm T := by
  have h0 : Tᵀ * StandardAlternatingMatrix₂ S g * T = StandardAlternatingMatrix₂ S g := h
  have hE : 0 < nm (StandardAlternatingMatrix₂ S g) := by
    rcases (matrixNorm_nonneg₅ (StandardAlternatingMatrix₂ S g)).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hz := eq_zero_of_nm_eq_zero.1 h'.symm
      have h2 := symplecticForm_mul_self (S := S) (g := g)
      rw [hz, zero_mul] at h2
      have := congrArg (fun M : Mat S (g + g) => M ⟨0, by omega⟩ ⟨0, by omega⟩) h2
      simp at this
  have h1 : nm (StandardAlternatingMatrix₂ S g) ≤ nm T * nm (StandardAlternatingMatrix₂ S g) * nm T := by
    calc nm (StandardAlternatingMatrix₂ S g) = nm (Tᵀ * StandardAlternatingMatrix₂ S g * T) := by rw [h0]
      _ ≤ nm (Tᵀ * StandardAlternatingMatrix₂ S g) * nm T := matrixNorm_mul_le₄ _ _
      _ ≤ nm T * nm (StandardAlternatingMatrix₂ S g) * nm T := by
          refine mul_le_mul_of_nonneg_right ?_ (matrixNorm_nonneg₅ T)
          exact (matrixNorm_mul_le₄ _ _).trans_eq (by rw [matrixNorm_transpose])
  have hT0 := matrixNorm_nonneg₅ T
  by_contra hc
  push_neg at hc
  have hxx : nm T * nm T < 1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hxx hE]
theorem Den.inv {e : ℕ} {T : Mat ℚ (g + g)} (h : Den e T) (hT : IsSymplecticMatrix T) : Den e T⁻¹ := by
  obtain ⟨he, M, hM⟩ := h
  refine ⟨he, -(StandardAlternatingMatrix₂ ℤ g * Mᵀ * StandardAlternatingMatrix₂ ℤ g), ?_⟩
  have key : zq (-(StandardAlternatingMatrix₂ ℤ g * Mᵀ * StandardAlternatingMatrix₂ ℤ g)) = -(StandardAlternatingMatrix₂ ℚ g * (zq M)ᵀ * StandardAlternatingMatrix₂ ℚ g) := by
    change (Int.castRingHom ℚ).mapMatrix (-(StandardAlternatingMatrix₂ ℤ g * Mᵀ * StandardAlternatingMatrix₂ ℤ g)) =
      -(StandardAlternatingMatrix₂ ℚ g * ((Int.castRingHom ℚ).mapMatrix M)ᵀ * StandardAlternatingMatrix₂ ℚ g)
    simp only [map_neg, map_mul, RingHom.mapMatrix_apply, symplecticForm_map, Matrix.transpose_map]
  rw [key, hM, hT.inv_eq]
  simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
theorem Den.mul {e e' : ℕ} {T T' : Mat ℚ n} (h : Den e T) (h' : Den e' T') :
    Den (e * e') (T * T') := by
  obtain ⟨he, M, hM⟩ := h
  obtain ⟨he', M', hM'⟩ := h'
  refine ⟨mul_ne_zero he he', M * M', ?_⟩
  have hz : zq (M * M') = zq M * zq M' := (Int.castRingHom ℚ).mapMatrix.map_mul M M'
  rw [hz, hM, hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem realSymplecticForm_eq_dotProduct_sub (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = fs x ⬝ᵥ sn y - sn x ⬝ᵥ fs y := by
  simp only [RealAlternatingForm, fs, sn, dotProduct, mulVec, Fin.sum_univ_add, StandardAlternatingMatrix₂, reindex_apply, submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.one_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul,
    Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_neg, sub_eq_add_neg]
  try ring
theorem tr_tr (a b : Fin (g + g) → ℝ) (F) : tr a (tr b F) = ee (RealAlternatingForm b a / 2) • tr (a + b) F := by
  have hl : ∀ u v w : Fin (g + g) → ℝ, RealAlternatingForm (u + v) w = RealAlternatingForm u w + RealAlternatingForm v w := by
    intro u v w
    simp [RealAlternatingForm, add_dotProduct]
  have hr : ∀ u v w : Fin (g + g) → ℝ, RealAlternatingForm u (v + w) = RealAlternatingForm u v + RealAlternatingForm u w := by
    intro u v w
    simp [RealAlternatingForm, Matrix.mulVec_add, dotProduct_add]
  have hee : ∀ s t : ℝ, ee (s + t) = ee s * ee t := by
    intro s t
    simp only [ee]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  funext x
  simp only [tr, Pi.smul_apply, smul_eq_mul]
  rw [hr b x a, hl a b x, add_assoc x a b, add_div, add_div, hee, hee]
  ring

end MumfordTateTateForms
