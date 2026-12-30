import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.PivotPattern
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.PivotArgument
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)
variable {n r j : ℕ}

def PivotLeftMatrix (n r j : ℕ) (x : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j x.2.1 x.2.2.1 x.2.2.2.1.1 x.2.2.2.1.2 (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT x.1))
def PivotUnipotentMatrix (n r j : ℕ) (x : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j) : Matrix (Fin n) (Fin n) Q.x.K :=
  Lo Q n r j x.2.2.2.2.1 * Q.nZS n r j x.2.2.2.2.2 * (Lo Q n r j x.2.2.2.2.1)⁻¹
def PivotRightMatrix (n r j : ℕ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (x : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j) :
    Matrix (Fin n) (Fin n) Q.x.K :=
  Lo Q n r j x.2.2.2.2.1 * upperLeftBlockEmbed n a₂ * (sM Q n r j a₁ a₂ x.1 x.2)⁻¹ * upperLeftBlockEmbed n a₁⁻¹

theorem leftFactor_eq_mul_rightFactor_mul_inv (h2r : 2 * r < n) (hrj : r ≤ j) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (ha₁ : IsUnit a₁.det)
    (ha₂ : IsUnit a₂.det) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    SectionLeftFactor Q n r j a₁ U p = Q.sX n r (Q.shiftedIndicatorMatrix n r j) * SectionRightFactor Q n r j a₂ p * (sM Q n r j a₁ a₂ U p)⁻¹ := by
  have hrn : r ≤ n := by omega
  have hA : IsUnit (SectionLeftFactor Q n r j a₁ U p).det := by
    rw [det_sectionLeftFactor Q n r j hrn hrj]; exact IsUnit.mk0 _ (det_upperLeftBlockEmbed_ne_zero hrn a₁ ha₁)
  have hS := isUnit_det_sM Q h2r hrj a₁ a₂ ha₁ ha₂ U p
  have e1 : SectionLeftFactor Q n r j a₁ U p * sM Q n r j a₁ a₂ U p = Q.sX n r (Q.shiftedIndicatorMatrix n r j) * SectionRightFactor Q n r j a₂ p := by
    rw [sM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
  rw [← e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]

theorem U1_eq (h2r : 2 * r < n) (a₁ : Matrix (Fin r) (Fin r) Q.x.K) (ha₁ : IsUnit a₁.det)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    U1 Q n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U)) =
      SectionLeftFactor Q n r j a₁ U p * upperLeftBlockEmbed n a₁⁻¹ := by
  have hrn : r ≤ n := by omega
  rw [SectionLeftFactor, U1, QS.factoredUnipotentSection, Matrix.mul_assoc (Q.splitBlockSectionMatrix n r j _ _ _ _ * Q.nZS n r j _), ← upperLeftBlockEmbed_mul₄ hrn,
    Matrix.mul_assoc (Q.upperLeftEmbedSplit _ r _), Matrix.mul_nonsing_inv _ ha₁, Matrix.mul_one]

set_option maxHeartbeats 800000 in
theorem core (h2r : 2 * r < n) (h1r : 1 ≤ r) (hrj : r ≤ j) (hjn : j < n)
    (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (ha₁ : IsUnit a₁.det) (ha₂ : IsUnit a₂.det)
    (s : Set ((QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j))
    (hg : HasBoundedEntriesOn s (fun x => sM Q n r j a₁ a₂ x.1 x.2))
    (hy : ∀ t, Bd s (fun x => x.2.2.2.2.1 t)) :
    (∀ t, Bd s (fun x => x.1 t)) ∧ (∀ t, Bd s (fun x => x.2.1 t)) ∧ (∀ t, Bd s (fun x => x.2.2.1 t)) ∧
      (∀ t, Bd s (fun x => x.2.2.2.1.1 t)) ∧ (∀ t, Bd s (fun x => x.2.2.2.1.2 t)) ∧
      (∀ t, Bd s (fun x => x.2.2.2.2.2 t)) := by
  have hrn : r ≤ n := by omega
  have hS : HasBoundedEntriesOn s (fun x => (sM Q n r j a₁ a₂ x.1 x.2)⁻¹) :=
    hg.inv _ fun x _ => det_orbitPoint_eq_inverse_mul Q n r j hrn hrj a₁ a₂ x.1 x.2
  have hLo := Lo_bd Q (s := s) (yk := fun x => x.2.2.2.2.1) hy
  have hLoi : HasBoundedEntriesOn s (fun x => (Lo Q n r j x.2.2.2.2.1)⁻¹) := hLo.inv 1 fun x _ => Lo_det Q _
  have hH : HasBoundedEntriesOn s (PivotRightMatrix Q n r j a₁ a₂) := ((hLo.mul (hasBoundedEntriesOn_const _)).mul hS).mul (hasBoundedEntriesOn_const _)
  have hN0 : HasBoundedEntriesOn s (PivotUnipotentMatrix Q n r j) :=
    solve Q hrn hrj hjn (2 * Q.dv) (tw_ne' Q) (PivotLeftMatrix Q n r j) (PivotUnipotentMatrix Q n r j) (PivotRightMatrix Q n r j a₁ a₂)
      (fun x => by rw [PivotLeftMatrix, PivotUnipotentMatrix, PivotRightMatrix]; exact key_eq Q h2r hrj a₁ a₂ ha₁ ha₂ x.1 x.2) hH
      (fun x c i h => by rw [PivotUnipotentMatrix]; exact conj_upperRightUnipotent_apply_of_le_or_le Q hrj _ _ c i h)
      (fun x i m hi hb hm => by rw [PivotLeftMatrix]; exact pivot_column_entry Q h2r hrj hjn _ _ _ _ _ i m hi hb hm)
      (fun x i c hi hb hc => by rw [PivotLeftMatrix]; exact pivot_column_top_entry Q h2r hrj hjn _ _ _ _ _ i c hi hb hc)
      (fun x m i hm hb hir hmi => by
        rw [PivotLeftMatrix, G_mid Q h2r hrj hjn _ _ _ _ _ m i hm hb hir, splitBlockSectionMatrix_apply_eq_zero_of_col_lt_row Q _ _ _ m i hm hmi])
      (fun x i hi hb => by rw [PivotLeftMatrix, G_mid Q h2r hrj hjn _ _ _ _ _ i i hi hb (by omega), splitBlockSectionMatrix_apply_diag])
      (fun x c i hc h0 hir hic => by
        rw [PivotLeftMatrix, G_low Q h2r hrj hjn _ _ _ _ _ c i hc h0 hir hic, G_top Q hrj _ _ _ _ _ c i hc, dif_neg (by omega)])
  have hN : HasBoundedEntriesOn s (fun x => Lo Q n r j x.2.2.2.2.1 * Q.nZS n r j x.2.2.2.2.2 * (Lo Q n r j x.2.2.2.2.1)⁻¹) := hN0
  have hZ2 : HasBoundedEntriesOn s (fun x => Q.nZS n r j x.2.2.2.2.2) := by
    refine ((hLoi.mul hN).mul hLo).congr fun x _ => ?_
    have hL : IsUnit (Lo Q n r j x.2.2.2.2.1).det := by rw [Lo_det]; exact isUnit_one
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hL, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL,
      Matrix.one_mul]
  have hz2 : ∀ t, Bd s (fun x => x.2.2.2.2.2 t) := fun t =>
    (hZ2 ⟨t.1.val, by have := t.1.isLt; omega⟩ ⟨j + 1 + t.2.val, by have := t.2.isLt; omega⟩).congr
      fun x _ => (upperRightUnipotent_apply_block Q hrn hrj _ t.1 t.2).symm
  have hB : HasBoundedEntriesOn s (fun x => SectionRightFactor Q n r j a₂ x.2) :=
    ((hLo.mul hZ2).mul (hasBoundedEntriesOn_const _)).congr fun x _ => by rw [SectionRightFactor, QS.factoredUnipotentSection]
  have hA : HasBoundedEntriesOn s (fun x => SectionLeftFactor Q n r j a₁ x.1 x.2) :=
    (((hasBoundedEntriesOn_const (Q.sX n r (Q.shiftedIndicatorMatrix n r j))).mul hB).mul hS).congr
      fun x _ => leftFactor_eq_mul_rightFactor_mul_inv Q h2r hrj a₁ a₂ ha₁ ha₂ x.1 x.2
  have hU1 : HasBoundedEntriesOn s (fun x =>
      U1 Q n r j x.2.1 x.2.2.1 x.2.2.2.1.1 x.2.2.2.1.2 (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT x.1))) :=
    (hA.mul (hasBoundedEntriesOn_const _)).congr fun x _ => U1_eq Q h2r a₁ ha₁ x.1 x.2
  have hMb : HasBoundedEntriesOn s (fun x => Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT x.1)) := fun c c' =>
    (hU1 ⟨c.val, by have := c.isLt; omega⟩ ⟨c'.val, by have := c'.isLt; omega⟩).congr fun x _ => by
      beta_reduce
      rw [U1_top Q hrj _ _ _ _ _ (⟨c.val, by have := c.isLt; omega⟩ : Fin n) ⟨c'.val, by have := c'.isLt; omega⟩ c.isLt,
        dif_pos c'.isLt]
  have hU : ∀ t, Bd s (fun x => x.1 t) := fun t =>
    (hMb ⟨t.1.1.val, by have := t.1.1.isLt; omega⟩ ⟨t.1.2.val, by have := t.1.2.isLt; omega⟩).congr
      fun x _ => (emb_U Q (by omega) x.1 t).symm
  have hz1 : ∀ t, Bd s (fun x => x.2.2.2.1.2 t) := fun t =>
    (hU1 ⟨t.1.val, by have := t.1.isLt; omega⟩ ⟨j + 1 + t.2.val, by have := t.2.isLt; omega⟩).congr fun x _ => by
      beta_reduce
      rw [U1_top Q hrj _ _ _ _ _ (⟨t.1.val, by have := t.1.isLt; omega⟩ : Fin n)
        ⟨j + 1 + t.2.val, by have := t.2.isLt; omega⟩ t.1.isLt, dif_neg (show ¬ (j + 1 + t.2.val < r) by omega), upperRightUnipotent_apply_block Q hrn hrj]
  have hZ1 : HasBoundedEntriesOn s (fun x => Q.nZS n r j x.2.2.2.1.2) := hasBoundedEntriesOn_upperRightUnipotent Q hz1
  have hUL : HasBoundedEntriesOn s (fun x => upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT x.1))) := hasBoundedEntriesOn_upperLeftBlockEmbed Q hMb
  have hJ : HasBoundedEntriesOn s (fun x => Q.splitBlockSectionMatrix n r j x.2.1 x.2.2.1 x.2.2.2.1.1 (fun _ => 0)) := by
    refine ((hU1.mul (hUL.inv 1 fun x _ => det_upperLeftBlockEmbed_upperLeftEmbedSplit Q _ _ _ _)).mul
      (hZ1.inv 1 fun x _ => det_upperRightUnipotent_eq_one Q n r j hrj _)).congr fun x _ => ?_
    have h1 : IsUnit (upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT x.1))).det := by
      rw [det_upperLeftBlockEmbed_upperLeftEmbedSplit]; exact isUnit_one
    have h2 : IsUnit (Q.nZS n r j x.2.2.2.1.2).det := by rw [det_upperRightUnipotent_eq_one Q n r j hrj]; exact isUnit_one
    rw [U1, Matrix.mul_assoc (Q.splitBlockSectionMatrix n r j _ _ _ _ * Q.nZS n r j _), Matrix.mul_nonsing_inv _ h1, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]
  refine ⟨hU, fun t => ?_, fun t => ?_, fun t => ?_, hz1, hz2⟩
  · exact (hJ ⟨r + t.1.val, by have := t.1.isLt; omega⟩ ⟨t.2.val, by have := t.2.isLt; omega⟩).congr
      fun x _ => (splitBlockSectionMatrix_apply_lowerLeft Q hrj hjn _ _ _ t).symm
  · exact (hJ ⟨r + t.1.1.val, by have := t.1.1.isLt; omega⟩ ⟨r + t.1.2.val, by have := t.1.2.isLt; omega⟩).congr
      fun x _ => (splitBlockSectionMatrix_apply_deltaCoord Q hrn _ _ _ t).symm
  · exact (hJ ⟨r + t.1.1.val, by have := t.1.1.isLt; omega⟩ ⟨r + t.1.2.val, by have := t.1.2.isLt; omega⟩).congr
      fun x _ => (splitBlockSectionMatrix_apply_baseCoord Q hrn _ _ _ t).symm

end ArtinGaloisProofs.OrbitBoundedCoordinates
