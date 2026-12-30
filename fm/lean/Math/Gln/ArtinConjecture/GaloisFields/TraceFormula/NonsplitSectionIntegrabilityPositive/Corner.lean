import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrabilityPositive.Triangularity
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrabilityPositiveCase
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.CoreIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem sumSplit {t : ℕ} {K : Type} [AddCommMonoid K] (h : t ≤ n) (g : Fin n → K) :
    ∑ k, g k = ∑ k, (if k.val < t then g k else 0) + ∑ d : Fin (n - t), g ⟨t + d.val, by have := d.isLt; omega⟩ := by
  have e1 : ∑ k, g k = ∑ k, (if k.val < t then g k else 0) + ∑ k, (if k.val < t then 0 else g k) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [e1]; congr 1
  symm
  refine Fintype.sum_of_injective (fun d : Fin (n - t) => (⟨t + d.val, by have := d.isLt; omega⟩ : Fin n))
    (fun a b e => Fin.ext (by have := congrArg Fin.val e; simp only at this; omega)) _ _ (fun k hk => ?_) (fun d => ?_)
  · rw [if_pos]; by_contra hlt
    exact hk ⟨⟨k.val - t, by have := k.isLt; omega⟩, Fin.ext (by simp only; omega)⟩
  · rw [if_neg (by simp only; omega)]

section P
variable (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
  (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K)

theorem section_mul_point_lowerLeft_entry (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (i c : Fin n) (hi : j ≤ i.val) (hc : c.val < r) :
    ∑ k, U0 Q n r j X yd yk i k * TriangularityOrbitPoint Q n r j X yd yk zz z k c =
      if i.val = c.val + (n - r) then 2 * Q.δv else 0 := by
  have e := rowEq1 Q X yd yk zz z h2 hrj hL i c
  rw [Finset.sum_congr rfl (fun k _ => by rw [h_low Q X yd yk zz z hrj i k hi]), h_low Q X yd yk zz z hrj i c hi,
    U_zero Q X yd yk i c (by omega) (by omega) (Or.inr hi), map_zero, zero_add] at e
  rw [e, dif_pos hi]
  split_ifs with hb
  · rw [h_top Q X yd yk zz z hrj _ c (by simp only; omega), NN_apply_of_col_lt Q zz z hrj _ c (by omega),
      if_pos (Fin.ext (by simp only; omega)), map_one, mul_one]
  · rw [h_top Q X yd yk zz z hrj _ c (by simp only; omega), NN_apply_of_col_lt Q zz z hrj _ c (by omega),
      if_neg (by simp only [ne_eq, Fin.ext_iff]; omega), map_zero, mul_zero]

def SectionLowerRightCornerCodim (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) (h : j ≤ n) :
    Matrix (Fin (n - j)) (Fin (n - j)) Q.x.K := fun d d' =>
  U0 Q n r j X yd yk ⟨j + d.val, by have := d.isLt; omega⟩ ⟨j + d'.val, by have := d'.isLt; omega⟩
def PointCornerBlockCodim (n r j : ℕ) (H : Matrix (Fin n) (Fin n) Q.x.K) (h : j ≤ n) (h' : r ≤ n) : Matrix (Fin (n - j)) (Fin (n - j)) Q.x.K :=
  fun d c => H ⟨j + d.val, by have := d.isLt; omega⟩ ⟨j + c.val - (n - r), by have := c.isLt; omega⟩

theorem corner1 (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) :
    SectionLowerRightCornerCodim Q n r j X yd yk (by omega) * PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega) = (2 * Q.δv) • 1 := by
  refine Matrix.ext fun d c => ?_
  have e := section_mul_point_lowerLeft_entry Q X yd yk zz z h2 hrj hL ⟨j + d.val, by have := d.isLt; omega⟩
    ⟨j + c.val - (n - r), by have := c.isLt; omega⟩ (by simp only; omega) (by simp only; have := c.isLt; omega)
  rw [sumSplit (t := j) (by omega), Finset.sum_eq_zero (fun k _ => by
    split_ifs with hk
    · rw [U_zero Q X yd yk _ k (by simp only; omega) (by simp only; omega) (Or.inr (by simp only; omega)), zero_mul]
    · rfl), zero_add] at e
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [SectionLowerRightCornerCodim, PointCornerBlockCodim]
  rw [e]
  by_cases hdc : d = c
  · subst hdc; rw [if_pos (by simp only; omega), if_pos rfl, smul_eq_mul, mul_one]
  · rw [if_neg (by simp only; intro h; exact hdc (Fin.ext (by omega))), if_neg hdc, smul_zero]

theorem det_sectionLowerRightCornerCodim (hrj : r < j) (h : j ≤ n) : (SectionLowerRightCornerCodim Q n r j X yd yk h).det = 1 := by
  have ht : (SectionLowerRightCornerCodim Q n r j X yd yk h).BlockTriangular id := fun d d' (hlt : d' < d) => by
    simp only [SectionLowerRightCornerCodim]
    exact U_zero Q X yd yk _ _ (by simp only; omega) (by simp only; exact Nat.add_lt_add_left hlt _) (Or.inl (by simp only; omega))
  rw [Matrix.det_of_upperTriangular ht]
  exact Finset.prod_eq_one fun d _ => by simp only [SectionLowerRightCornerCodim]; exact U_diag Q X yd yk _

theorem Cc_eq1 (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) :
    SectionLowerRightCornerCodim Q n r j X yd yk (by omega) = (2 * Q.δv * ((2 * Q.δv) ^ (n - j))⁻¹) •
      (PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega)).adjugate := by
  have hc := corner1 Q X yd yk zz z h2 hrj hL hjn
  have hd : (PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega)).det = (2 * Q.δv) ^ (n - j) := by
    have := congrArg Matrix.det hc
    rw [Matrix.det_mul, det_sectionLowerRightCornerCodim Q X yd yk hrj, one_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    exact this
  have h0 : (2 * Q.δv) ≠ 0 := mul_ne_zero two_ne_zero (delta_ne_zero₂ Q)
  have hinv : (PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega))⁻¹ = (2 * Q.δv)⁻¹ • SectionLowerRightCornerCodim Q n r j X yd yk (by omega) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, hc, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have e2 : SectionLowerRightCornerCodim Q n r j X yd yk (by omega) = (2 * Q.δv) • (PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega))⁻¹ := by
    rw [hinv, smul_smul, mul_inv_cancel₀ h0, one_smul]
  rw [e2, Matrix.inv_def, hd, Ring.inverse_eq_inv, smul_smul]

theorem HL1_mul_Cc1 (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) :
    PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega) * SectionLowerRightCornerCodim Q n r j X yd yk (by omega) = (2 * Q.δv) • 1 := by
  have h0 : (2 * Q.δv) ≠ 0 := mul_ne_zero two_ne_zero (delta_ne_zero₂ Q)
  have hc := corner1 Q X yd yk zz z h2 hrj hL hjn
  have hc1 : ((2 * Q.δv)⁻¹ • SectionLowerRightCornerCodim Q n r j X yd yk (by omega)) *
      PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j X yd yk zz z) (by omega) (by omega) = 1 := by
    rw [Matrix.smul_mul, hc, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have hc2 := mul_eq_one_comm.1 hc1
  rw [Matrix.mul_smul] at hc2
  rw [← hc2, smul_smul, mul_inv_cancel₀ h0, one_smul]
end P
end ArtinGaloisProofs.CoreIntegrabilityPositiveCase
