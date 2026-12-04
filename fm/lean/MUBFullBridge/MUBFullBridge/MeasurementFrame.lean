import MUBFullBridge.MeasurementFrameData

/-!
# The fixed twenty physical measurement rows

Rows are the first five rays in each of the four recorded bases. Columns are
the 66 increasing pairs in complex twelve-space. The coordinate trace row
has six unit entries. The Gram identity below uses the exact original
quaternionic Gram table and fixes the Euclidean operator norm used in cell
perturbation estimates.
-/

namespace MUBFullBridge.MeasurementFrame

noncomputable section

open MUBFullBridge.QuaternionicBridge
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

private theorem div_five_eq_zero (r : Fin 20) : (physicalBasisIndex r).val = 0 ↔ r.val < 5 := by
  change r.val / 5 = 0 ↔ r.val < 5
  omega

theorem rowWeight_mul_length (r : Fin 20) : rowWeight r * rayNormSq (physicalMeasurement r) = 6 := by
  rw [physicalMeasurement_normSq]
  simp only [rowWeight, div_five_eq_zero]
  split <;> norm_num

theorem rowWeight_eq (r : Fin 20) : rowWeight r = 6 / rayNormSq (physicalMeasurement r) := by
  apply (eq_div_iff ?_).mpr (rowWeight_mul_length r)
  rw [physicalMeasurement_normSq]
  split <;> norm_num

/-- Complex Gram pairing of two uncentered rows is their squared quaternionic overlap. -/
theorem physicalCovector_gram (b v : RayVector) :
    (∑ p, physicalCovector b p * conj (physicalCovector v p)) =
      Complex.ofReal (Quaternion.normSq (innerH b v)) := by
  let f (i j : KetIndex) := conj (ketOne b i) * conj (ketTwo b j) * rayMinor v i j
  calc
    _ = ∑ p : Pair12, (f (ketIndex p.1.1) (ketIndex p.1.2) +
                          f (ketIndex p.1.2) (ketIndex p.1.1)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [physicalCovector, f, rayMinor]
      ring
    _ = ∑ i : Fin 12, ∑ j : Fin 12, f (ketIndex i) (ketIndex j) :=
      triangle_sum (fun i j => f (ketIndex i) (ketIndex j)) (by simp [f, rayMinor])
    _ = ∑ i, ∑ j, f i j := by
      simp_rw [Equiv.sum_comp ketIndex]
      exact ketIndex.sum_comp (fun i => ∑ j, f i j)
    _ = _ := measurement_on_ray_minors b v

private theorem tracePair_eq (i j : Fin 6) : tracePair i = tracePair j ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext (congrArg (fun p : Pair12 => p.val.1.val) h)
  · exact congrArg tracePair

private theorem trace_on_pair (i : Fin 6) : traceEntry (tracePair i) = 1 := by
  simp [traceEntry, tracePair_eq]

theorem traceEntry_rule (p : Pair12) :
    traceEntry p = if p.1.1.val < 6 ∧ p.1.2.val = p.1.1.val + 6 then 1 else 0 := by
  split_ifs with h
  · let k : Fin 6 := ⟨p.1.1.val, h.1⟩
    have he : p = tracePair k := by
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext rfl
      · apply Fin.ext
        change p.1.2.val = 6 + p.1.1.val
        omega
    rw [he, trace_on_pair]
  · have hne (k : Fin 6) : p ≠ tracePair k := by
      rintro rfl
      apply h
      change k.val < 6 ∧ 6 + k.val = k.val + 6
      exact ⟨k.isLt, Nat.add_comm _ _⟩
    simp [traceEntry, hne]

private theorem ket_trace_left (i : Fin 6) : ketIndex (tracePair i).1.1 = .inl i :=
  (finSumFinEquiv (m := 6) (n := 6)).symm_apply_apply (.inl i)

private theorem ket_trace_right (i : Fin 6) : ketIndex (tracePair i).1.2 = .inr i :=
  (finSumFinEquiv (m := 6) (n := 6)).symm_apply_apply (.inr i)

private theorem trace_real (p : Pair12) : conj (traceEntry p) = traceEntry p := by
  simp [traceEntry]

private theorem trace_dot (f : Pair12 → ℂ) :
    (∑ p, f p * traceEntry p) = ∑ k, f (tracePair k) := by
  simp only [traceEntry, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem measure_dot_trace (b : RayVector) :
    (∑ p, physicalCovector b p * traceEntry p) = (rayNormSq b : ℂ) := by
  rw [trace_dot]
  simp only [physicalCovector, ket_trace_left, ket_trace_right]
  rw [← map_sum, physical_trace, Complex.conj_ofReal]

private theorem trace_dot_measure (b : RayVector) :
    (∑ p, traceEntry p * conj (physicalCovector b p)) = (rayNormSq b : ℂ) := by
  have h := congrArg conj (measure_dot_trace b)
  simpa [trace_real, mul_comm] using h

private theorem trace_dot_trace : (∑ p, traceEntry p * traceEntry p) = 6 := by
  rw [trace_dot]
  simp [trace_on_pair]

private theorem indices_eq {r t : Fin 20}
    (hb : physicalBasisIndex r = physicalBasisIndex t)
    (hc : physicalColumnIndex r = physicalColumnIndex t) : r = t := by
  have hb' : r.val / 5 = t.val / 5 := congrArg Fin.val hb
  have hc' : r.val % 5 = t.val % 5 := congrArg Fin.val hc
  exact Fin.ext (by omega)

private theorem weighted_cross {r t : Fin 20}
    (h : (physicalBasisIndex r).val < (physicalBasisIndex t).val) :
    rowWeight r * rowWeight t * Quaternion.normSq (innerH (physicalMeasurement r)
      (physicalMeasurement t)) = 6 := by
  have hh := congrArg realQuadratic (Mub6.Quaternionic.between_basis_norm
    (physicalBasisIndex r) (physicalBasisIndex t) (physicalColumnIndex r) (physicalColumnIndex t) h)
  simp only [realQuadratic_times, realQuaternion_normSq] at hh
  have hf (a : ℤ) : realQuadratic (Mub6.Quaternionic.r a) = (a : ℝ) := by
    simp [realQuadratic, Mub6.Quaternionic.r]
  simp only [hf, Int.cast_ofNat, Int.cast_mul] at hh
  rw [physicalMeasurement_gram, Quaternion.normSq_smul]
  by_cases hr : (physicalBasisIndex r).val = 0 <;>
    by_cases ht : (physicalBasisIndex t).val = 0 <;>
    simp [Mub6.Quaternionic.lengthSq, rowWeight, measurementScale, hr, ht] at hh ⊢ <;> linarith

private theorem weighted_orthogonal {r t : Fin 20} (hr : r ≠ t)
    (hb : physicalBasisIndex r = physicalBasisIndex t) :
    rowWeight r * rowWeight t * Quaternion.normSq (innerH (physicalMeasurement r)
      (physicalMeasurement t)) = 0 := by
  have hc : physicalColumnIndex r ≠ physicalColumnIndex t := fun h => hr (indices_eq hb h)
  rw [physicalMeasurement_gram, hb, Mub6.Quaternionic.within_basis_gram, if_neg hc]
  have hzero : realQuaternion (Mub6.Quaternionic.scalar 0) = 0 := by
    ext <;> simp [realQuaternion, realQuadratic, Mub6.Quaternionic.scalar, Mub6.Quaternionic.r] <;> rfl
  simp [hzero]

private theorem weighted_self (r : Fin 20) :
    rowWeight r * rowWeight r * Quaternion.normSq (innerH (physicalMeasurement r)
      (physicalMeasurement r)) = 36 := by
  rw [innerH_self, Quaternion.normSq_coe]
  calc
    _ = (rowWeight r * rayNormSq (physicalMeasurement r)) ^ 2 := by ring
    _ = _ := by rw [rowWeight_mul_length]; norm_num

private theorem weighted_overlap (r t : Fin 20) :
    rowWeight r * rowWeight t * Quaternion.normSq (innerH (physicalMeasurement r)
      (physicalMeasurement t)) =
      if r = t then 36 else if physicalBasisIndex r = physicalBasisIndex t then 0 else 6 := by
  split_ifs with h₁ h₂
  · subst t; exact weighted_self r
  · exact weighted_orthogonal h₁ h₂
  · rcases lt_or_gt_of_ne h₂ with h | h
    · exact weighted_cross h
    · rw [← innerH_conj_symm, Quaternion.normSq_star, mul_comm (rowWeight r)]
      exact weighted_cross h

/-- Twenty-by-twenty Gram matrix. Each diagonal block is 36I₅−6J₅. -/
theorem frame_gram_entry (r t : Fin 20) :
    (frame * frameᴴ) r t =
      if r = t then 30 else if physicalBasisIndex r = physicalBasisIndex t then -6 else 0 := by
  let br := physicalMeasurement r
  let bt := physicalMeasurement t
  have hexpand (p : Pair12) : frame r p * conj (frame t p) =
      ((rowWeight r : ℂ) * (rowWeight t : ℂ)) *
        (physicalCovector br p * conj (physicalCovector bt p)) -
      (rowWeight r : ℂ) * (physicalCovector br p * traceEntry p) -
      (rowWeight t : ℂ) * (traceEntry p * conj (physicalCovector bt p)) +
      traceEntry p * traceEntry p := by
    simp [frame, br, bt, trace_real]; ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hexpand,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, physicalCovector_gram,
    measure_dot_trace, trace_dot_measure, trace_dot_trace]
  have hrc : (rowWeight r : ℂ) * (rayNormSq br : ℂ) = 6 := by exact_mod_cast rowWeight_mul_length r
  have htc : (rowWeight t : ℂ) * (rayNormSq bt : ℂ) = 6 := by exact_mod_cast rowWeight_mul_length t
  have hw : (rowWeight r : ℂ) * (rowWeight t : ℂ) * Complex.ofReal
      (Quaternion.normSq (innerH br bt)) =
      Complex.ofReal (if r = t then 36 else if physicalBasisIndex r = physicalBasisIndex t then 0 else 6) := by
    exact_mod_cast weighted_overlap r t
  rw [hrc, htc, hw]
  split_ifs <;> norm_num

/-- Indicator of the four five-row blocks. -/
def blockIndicator : Matrix (Fin 20) (Fin 4) ℂ := fun r b =>
  if physicalBasisIndex r = b then 1 else 0

theorem frame_gram :
    frame * frameᴴ = (36 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℂ) -
      (6 : ℝ) • (blockIndicator * blockIndicatorᴴ) := by
  have hblock (r t : Fin 20) : (blockIndicator * blockIndicatorᴴ) r t =
      if physicalBasisIndex t = physicalBasisIndex r then 1 else 0 := by
    change (∑ b, (if physicalBasisIndex r = b then (1:ℂ) else 0) *
      conj (if physicalBasisIndex t = b then (1:ℂ) else 0)) = _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split <;> simp_all
  ext r t
  rw [frame_gram_entry, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hblock, Matrix.one_apply]
  by_cases h : r = t
  · subst t; norm_num
  · by_cases he : physicalBasisIndex r = physicalBasisIndex t
    · norm_num [h, he]
    · norm_num [h, he, Ne.symm he]

private abbrev AugIndex := Pair12 ⊕ (Fin 6 × Fin 4)

private def augmented : Matrix (Fin 20) AugIndex ℂ := fun r =>
  Sum.elim (frame r) (fun kb => blockIndicator r kb.2)

private theorem augmented_gram : augmented * augmentedᴴ =
    (36 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℂ) := by
  have hadd : augmented * augmentedᴴ =
      frame * frameᴴ + (6 : ℝ) • (blockIndicator * blockIndicatorᴴ) := by
    ext r t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, augmented, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      nsmul_eq_mul, Complex.ofReal_ofNat]
    norm_num
  rw [hadd, frame_gram, sub_add_cancel]

private theorem augmented_norm : ‖augmented‖ = 6 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self augmentedᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, augmented_gram,
    norm_smul, norm_one] at h
  norm_num at h
  nlinarith [norm_nonneg augmented]

/-- For bounding the action of the centered physical frame on all complex
66-coordinate inputs, the cost is the ratio of Euclidean output and input norms. -/
theorem frame_op_le_six : ‖frame‖ ≤ 6 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let y : CVec AugIndex := WithLp.toLp 2 (Sum.elim (fun p => x p) (fun _ => 0))
  have hn : ‖y‖ = ‖x‖ := by
    have h : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [y, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have he : augmented.toEuclideanLin y = frame.toEuclideanLin x := by
    ext r
    change (∑ k, augmented r k * y k) = _
    simp [y, augmented, Fintype.sum_sum_type]
    rfl
  have h := augmented.l2_opNorm_mulVec y
  change ‖augmented.toEuclideanLin y‖ ≤ ‖augmented‖ * ‖y‖ at h
  rw [he, hn, augmented_norm] at h
  exact h

/-- The actual compound matrix on increasing complex ambient and kernel indices. -/
def exteriorOfW (W : Matrix KetIndex (Fin 8) ℂ) : Matrix Pair12 Pair8 ℂ := fun q p =>
  exteriorEntry W (ketIndex q.1.1) (ketIndex q.1.2) p

private theorem physicalCovector_pullback (W : Matrix KetIndex (Fin 8) ℂ)
    (b : RayVector) (p : Pair8) :
    (∑ q, physicalCovector b q * exteriorOfW W q p) = projectedMeasurementRow W b p := by
  let f (i j : KetIndex) := conj (ketOne b i) * conj (ketTwo b j) * exteriorEntry W i j p
  calc
    _ = ∑ q : Pair12, (f (ketIndex q.1.1) (ketIndex q.1.2) +
                        f (ketIndex q.1.2) (ketIndex q.1.1)) := by
      apply Finset.sum_congr rfl
      intro q _
      simp [physicalCovector, exteriorOfW, f, exteriorEntry, rayMinor]
      ring
    _ = ∑ i : Fin 12, ∑ j : Fin 12, f (ketIndex i) (ketIndex j) :=
      triangle_sum (fun i j => f (ketIndex i) (ketIndex j)) (by
        intro i
        dsimp [f, exteriorEntry]
        ring)
    _ = ∑ i, ∑ j, f i j := by
      simp_rw [Equiv.sum_comp ketIndex]
      exact ketIndex.sum_comp (fun i => ∑ j, f i j)
    _ = _ := rfl

theorem trace_pullback (W : Matrix KetIndex (Fin 8) ℂ) (p : Pair8) :
    (∑ q, traceEntry q * exteriorOfW W q p) = projectedTraceRow W p := by
  rw [show (∑ q, traceEntry q * exteriorOfW W q p) =
      ∑ q, exteriorOfW W q p * traceEntry q by simp [mul_comm], trace_dot]
  simp only [exteriorOfW, ket_trace_left, ket_trace_right, projectedTraceRow]

/-- Compatibility between the physically centered rows in the kernel-coordinate
theorem and multiplication of the fixed frame by the exterior-square operator. -/
theorem selected_frame_pullback (W : Matrix KetIndex (Fin 8) ℂ) (sel : Fin 16 → Fin 20) :
    projectedSelectedH physicalMeasurement sel W = (frame * exteriorOfW W).submatrix sel id := by
  ext r p
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, frame, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, trace_pullback, physicalCovector_pullback,
    projectedSelectedH, rowWeight_eq, Complex.ofReal_div, Complex.ofReal_ofNat]

#print axioms traceEntry_rule
#print axioms trace_pullback
#print axioms selected_frame_pullback

#print axioms rowWeight_mul_length
#print axioms rowWeight_eq
#print axioms physicalCovector_gram
#print axioms frame_gram_entry
#print axioms frame_gram
#print axioms frame_op_le_six

end
end MUBFullBridge.MeasurementFrame
