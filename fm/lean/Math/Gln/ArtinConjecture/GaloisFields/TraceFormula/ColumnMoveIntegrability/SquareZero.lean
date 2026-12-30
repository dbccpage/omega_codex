import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.Defs
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

def ColumnNilpotentPart {a : ℕ} (r : ℕ) (c : Fin a → Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i m =>
  if h : i.val < a ∧ m.val = a then c ⟨i.val, h.1⟩ else 0

theorem cMat_eq {a r : ℕ} (c : Fin a → Q.x.K) : cMat Q r c = 1 + ColumnNilpotentPart Q r c := by
  refine Matrix.ext fun i m => ?_
  simp only [cMat, ColumnNilpotentPart, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> first | (exfalso; subst_vars; omega) | simp

theorem Nc_mul_Nc_eq_zero {a r : ℕ} (c d : Fin a → Q.x.K) : ColumnNilpotentPart Q r c * ColumnNilpotentPart Q r d = 0 := by
  refine Matrix.ext fun i m => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [ColumnNilpotentPart, Matrix.of_apply]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

theorem Nc_map_neg {a r : ℕ} (c : Fin a → Q.x.K) : ColumnNilpotentPart Q r (-c) = -ColumnNilpotentPart Q r c := by
  refine Matrix.ext fun i m => ?_
  simp only [ColumnNilpotentPart, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem cMat_inv {a r : ℕ} (c : Fin a → Q.x.K) : cMat Q r (-c) * cMat Q r c = 1 := by
  rw [cMat_eq, cMat_eq, Nc_map_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp [Nc_mul_Nc_eq_zero]

theorem cMat_inv' {a r : ℕ} (c : Fin a → Q.x.K) : cMat Q r c * cMat Q r (-c) = 1 := by
  have := cMat_inv Q (r := r) (-c)
  rwa [neg_neg] at this

theorem cHat_ge {a r : ℕ} (c : Fin a → Q.x.K) (i : Fin r) (hi : a ≤ i.val) : cHat Q r c i = 0 := by
  simp only [cHat]; rw [dif_neg (by omega)]

theorem wR_eq_one_of_val_eq_zero {n r j : ℕ} (hjn : j < n) (yk : QL.TYk n r j → Q.x.K) (t : Fin (n - (j - 1) - 1)) (ht : t.val = 0) :
    sectionUnipotentRowEntry Q yk t = 1 := by
  simp only [sectionUnipotentRowEntry]
  rw [dif_pos (by omega)]
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  rw [if_pos (Fin.ext (by simp [ht]))]

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem c1 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    firstColumn Q (Tm Q c q).2.2.1.2 = cMat Q r c *ᵥ (firstColumn Q q.2.2.1.2 - cHat Q r c) := by
  have h0 : 0 < n - (j - 1) - 1 := by omega
  funext i
  simp only [firstColumn, Tm, Matrix.mulVec, dotProduct, Pi.sub_apply, dif_pos h0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wR_eq_one_of_val_eq_zero Q hjn _ _ rfl, mul_one]

theorem c2 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    firstColumn Q (Tm Q c q).2.2.2.2 = firstColumn Q q.2.2.2.2 - cHat Q r c := by
  have h0 : 0 < n - (j - 1) - 1 := by omega
  funext i
  simp only [firstColumn, Tm, Pi.sub_apply, dif_pos h0]
  rw [wR_eq_one_of_val_eq_zero Q hjn _ _ rfl, mul_one]

omit hjn hnj in
theorem m5 (c : Fin (j - 1 + r - n + 1) → Q.x.K) :
    IsUnit (upperLeftBlockEmbed n (cMat Q r c) * upperUnipotentColumn n r j (-(cHat Q r c))).det := by
  rw [Matrix.det_mul]
  refine IsUnit.mul (Matrix.isUnit_det_of_right_inverse (B := upperLeftBlockEmbed n (cMat Q r (-c))) ?_) ?_
  · rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ (by omega), cMat_inv', ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂]
  · rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.nCol_eq (by omega)]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)

omit h2r hr0 hrj hjn hnj in
theorem emb_glue (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) :
    Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByColumn Q h U c)) = Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) + ColumnNilpotentPart Q r c := by
  refine Matrix.ext fun i m => ?_
  simp only [QS.upperLeftEmbedSplit, QS.uT, extendByColumn, extendByZeroColumn, ColumnNilpotentPart, Matrix.of_apply, Matrix.add_apply, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Nc_mul_upperLeftEmbedSplit_eq_self (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) :
    ColumnNilpotentPart Q r c * Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) = ColumnNilpotentPart Q r c := by
  refine Matrix.ext fun i m => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j - 1 + r - n + 1, by omega⟩]
  · simp only [QS.upperLeftEmbedSplit, QS.uT, extendByZeroColumn, ColumnNilpotentPart, Matrix.of_apply, Fin.ext_iff, Fin.lt_def, and_true]
    split_ifs <;> first | (exfalso; omega) | simp | (exfalso; simp_all; omega)
  · intro s _ hs
    simp only [ColumnNilpotentPart, Matrix.of_apply]
    rw [dif_neg (fun h' => hs (Fin.ext h'.2)), zero_mul]
  · simp

theorem m1 (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) (a₁ : Matrix (Fin r) (Fin r) Q.x.K) :
    upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByColumn Q h U c)) * a₁) =
      upperLeftBlockEmbed n (cMat Q r c) * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) * a₁) := by
  rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ (by omega), ← Matrix.mul_assoc, cMat_eq, Matrix.add_mul, Matrix.one_mul,
    Nc_mul_upperLeftEmbedSplit_eq_self Q h2r hr0 hrj hjn hnj h U c, emb_glue Q h U c]
end

end ArtinGaloisProofs.ColumnMoveIntegrability
