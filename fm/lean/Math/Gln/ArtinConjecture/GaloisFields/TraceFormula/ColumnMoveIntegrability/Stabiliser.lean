import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.SquareZero
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem tw_ne : (2 : Q.x.K) * Q.dv ≠ 0 := by
  have h : algebraMap k Q.x.K (2 * G.δ) ≠ 0 := (map_ne_zero _).2 (mul_ne_zero two_ne_zero G.δne)
  rwa [map_mul, map_ofNat] at h

theorem map_shiftedIndicatorMatrix_apply (n r j : ℕ) (i : Fin (n - r)) (c : Fin r) :
    Q.e.f (Q.shiftedIndicatorMatrix n r j i c) = if i.val = n - 2 * r + c.val ∧ j + r - n ≤ c.val then 1 else 0 := by
  simp only [QS.shiftedIndicatorMatrix]
  split_ifs <;> simp

def NCm (n r j : ℕ) (v : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i s =>
  if h : s.val = j ∧ i.val < r then v ⟨i.val, h.2⟩ else 0

def OrbitPointNilpotentPart (n r j : ℕ) : Matrix (Fin n) (Fin n) Q.x.K := of fun i s =>
  if h : r ≤ i.val ∧ s.val < r then 2 * Q.dv * Q.e.f (Q.shiftedIndicatorMatrix n r j ⟨i.val - r, by omega⟩ ⟨s.val, h.2⟩) else 0

def CornerNilpotentPart {a : ℕ} (n r : ℕ) (c : Fin a → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i s =>
  if h : i.val < r ∧ s.val < r then ColumnNilpotentPart Q r c ⟨i.val, h.1⟩ ⟨s.val, h.2⟩ else 0

theorem nCol_eq1 {n r j : ℕ} (hrj : r ≤ j) (v : Fin r → Q.x.K) : upperUnipotentColumn n r j v = 1 + NCm Q n r j v := by
  refine Matrix.ext fun i s => ?_
  simp only [upperUnipotentColumn, NCm, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem sX_eJS_eq_one_add_Em {n r j : ℕ} : Q.sX n r (Q.shiftedIndicatorMatrix n r j) = 1 + OrbitPointNilpotentPart Q n r j := by
  refine Matrix.ext fun i s => ?_
  simp only [QS.sX, OrbitPointNilpotentPart, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem upperLeftBlockEmbed_eq_one_add_nilpotent {a n r : ℕ} (c : Fin a → Q.x.K) : upperLeftBlockEmbed n (cMat Q r c) = 1 + CornerNilpotentPart Q n r c := by
  refine Matrix.ext fun i s => ?_
  simp only [upperLeftBlockEmbed, CornerNilpotentPart, ColumnNilpotentPart, cMat, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

omit hr0 hjn in
theorem orbitPointNilpotentPart_mul_columnMatrix_eq_zero (c : Fin (j - 1 + r - n + 1) → Q.x.K) : OrbitPointNilpotentPart Q n r j * NCm Q n r j (-(cHat Q r c)) = 0 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [OrbitPointNilpotentPart, NCm, Matrix.of_apply, map_shiftedIndicatorMatrix_apply, Pi.neg_apply]
  split_ifs <;> first | (rw [cHat_ge Q c _ (by simp only; omega)]; simp) | simp

theorem columnNilpotent_mul_orbitNilpotent (c : Fin (j - 1 + r - n + 1) → Q.x.K) : NCm Q n r j (-(cHat Q r c)) * OrbitPointNilpotentPart Q n r j = -CornerNilpotentPart Q n r c := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, hjn⟩]
  · have hdv : Q.dv ≠ 0 := right_ne_zero_of_mul (tw_ne Q)
    simp only [OrbitPointNilpotentPart, NCm, CornerNilpotentPart, ColumnNilpotentPart, Matrix.of_apply, map_shiftedIndicatorMatrix_apply, Pi.neg_apply, Matrix.neg_apply, cHat, true_and]
    split_ifs <;> first | (exfalso; omega) | simp | skip
    all_goals first
      | (exfalso; omega)
      | (rw [div_mul_cancel₀ _ (tw_ne Q)])
  · intro s _ hs
    simp only [NCm, Matrix.of_apply]
    rw [dif_neg (fun h' => hs (Fin.ext h'.1)), zero_mul]
  · simp

omit h2r hr0 hrj hjn hnj in
theorem NbN (c : Fin (j - 1 + r - n + 1) → Q.x.K) : CornerNilpotentPart Q n r c * NCm Q n r j (-(cHat Q r c)) = 0 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [CornerNilpotentPart, ColumnNilpotentPart, NCm, Matrix.of_apply, Pi.neg_apply]
  split_ifs <;> first | (rw [cHat_ge Q c _ (by simp only; omega)]; simp) | simp

omit h2r hr0 hrj hjn hnj in
theorem NbE (c : Fin (j - 1 + r - n + 1) → Q.x.K) : CornerNilpotentPart Q n r c * OrbitPointNilpotentPart Q n r j = 0 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [CornerNilpotentPart, OrbitPointNilpotentPart, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem m4 (c : Fin (j - 1 + r - n + 1) → Q.x.K) :
    Q.sX n r (Q.shiftedIndicatorMatrix n r j) * upperUnipotentColumn n r j (-(cHat Q r c)) =
      upperLeftBlockEmbed n (cMat Q r c) * upperUnipotentColumn n r j (-(cHat Q r c)) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) := by
  rw [sX_eJS_eq_one_add_Em, nCol_eq1 Q hrj.le, upperLeftBlockEmbed_eq_one_add_nilpotent]
  have h1 := orbitPointNilpotentPart_mul_columnMatrix_eq_zero Q h2r hrj hnj c
  have h2 := columnNilpotent_mul_orbitNilpotent Q h2r hr0 hrj hjn hnj c
  have h3 := NbN Q (n := n) (j := j) c
  have h4 := NbE Q (n := n) (j := j) c
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1, h3, h2, h4, add_zero]
  abel
end

end ArtinGaloisProofs.ColumnMoveIntegrability
