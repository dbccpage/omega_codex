import MUBFullBridge.MeasurementFrameData
import MUBFullBridge.MatrixEvidence
import MUBFullBridge.WitnessMatrixBounds

/-!
# Rounding the twenty physical measurement covectors

The task is to compare the exact centered exterior measurement matrix to the
matrix formed from the rounded Gaussian bras of the four original bases. The
cost is the Frobenius norm over all twenty rows and all 66 increasing pairs.
-/

namespace MUBFullBridge.MeasurementFrameRounding

open QuaternionicBridge WithLp
open scoped ComplexConjugate

private abbrev IQ := Mub6.Quaternionic.R
private abbrev C2 := IQ × IQ
private def neg (q : IQ) : IQ := (-q.1, -q.2)
private def twice (q : IQ) : IQ := (2*q.1, 2*q.2)

/-- Constant and radical coefficients of a conjugate ket entry. The real and
imaginary integer pairs encode twice the entry over ℤ[√3]. -/
private def coeff (r : Fin 20) (second : Bool) (j : Fin 12) : C2 :=
  let b := physicalBasisIndex r
  let q (i : Fin 6) := Mub6.Quaternionic.entries b (physicalColumnIndex r) i
  let raw : C2 := match finSumFinEquiv.symm j with
    | .inl i => if second then (neg (q i).jj, (q i).kk) else ((q i).re, neg (q i).ii)
    | .inr i => if second then ((q i).re, (q i).ii) else ((q i).jj, (q i).kk)
  if b.val = 0 then (twice raw.1, twice raw.2) else raw

private def weight (q : C2) : Int := q.1.2^2 + q.2.2^2
private def constantSq (q : C2) : Int := q.1.1^2 + q.2.1^2
private def mixed (q : C2) : Int := q.1.1*q.1.2 + q.2.1*q.2.2

private abbrev scaleZ : Int := 100000000000000
private abbrev digitZ : Int := 86602540378443
private def roundInt (q : IQ) : Int := q.1 * (scaleZ/2) + q.2 * digitZ

/-- The row selector here uses four blocks of five retained columns, in the
order of the Rust measurement matrix. -/
def measurementAt (r : Fin 20) (second : Bool) (j : Fin 12) : MatrixEvidence.Gauss :=
  MatrixEvidence.measurement (2 * (6*(r.val/5) + r.val%5) + second.toNat) j.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem coefficient_receipt : ∀ (r : Fin 20) (s : Bool),
    (∑ j, weight (coeff r s j)) ≤ (if r.val < 5 then 0 else 4) ∧
    (∑ j, (constantSq (coeff r s j) + 3*weight (coeff r s j))) ≤ 24 ∧
    ∀ j, mixed (coeff r s j) = 0 ∧
      measurementAt r s j = (roundInt (coeff r s j).1, roundInt (coeff r s j).2) := by
  have digit : Nat.sqrt (3 * CompactCover.scale ^ 2) = 173205080756887 :=
    (Nat.eq_sqrt.mpr (by norm_num [CompactCover.scale])).symm
  simp only [measurementAt, MatrixEvidence.measurement, digit]
  decide

noncomputable section

abbrev S : ℝ := 100000000000000
private abbrev cut : ℝ := 86602540378443 / S

private theorem cut_bounds :
    0 ≤ Real.sqrt 3 / 2 - cut ∧ Real.sqrt 3 / 2 - cut ≤ 1 / S := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have h₁ : (2 * cut)^2 ≤ (Real.sqrt 3)^2 := by rw [h]; norm_num [cut, S]
  have h₂ : (Real.sqrt 3)^2 ≤ (2 * (cut+1/S))^2 := by rw [h]; norm_num [cut, S]
  have a := (sq_le_sq₀ (by norm_num [cut, S] : 0 ≤ 2*cut) (Real.sqrt_nonneg _)).mp h₁
  have b := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num [cut, S] : 0 ≤ 2*(cut+1/S))).mp h₂
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [mul_comm] using a))
  · exact sub_le_iff_le_add.mpr ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [mul_comm, add_comm] using b))

private def evalR (x : ℝ) (a : IQ) : ℝ := (a.1 : ℝ)/2 + a.2*x
private def val (x : ℝ) (a : C2) : ℂ := ⟨evalR x a.1, evalR x a.2⟩

private def row (r : Fin 20) (s : Bool) (x : ℝ) : CVec (Fin 12) :=
  toLp 2 fun j => val x (coeff r s j)

/-- The rounded bras are the decoded Gaussian rows used by the replay. -/
def roundedBra (r : Fin 20) (s : Bool) : CVec (Fin 12) :=
  toLp 2 fun j => (⟨((measurementAt r s j).1 : ℝ)/S, ((measurementAt r s j).2 : ℝ)/S⟩ : ℂ)

private theorem rounded_eq (r : Fin 20) (s : Bool) : roundedBra r s = row r s cut := by
  ext j
  simp [roundedBra, row, ((coefficient_receipt r s).2.2 j).2, val, evalR, roundInt, cut, S]
  constructor <;> ring

@[simp] private theorem topRe (q : Quaternion ℝ) : (symplecticTop q).re = q.re := rfl
@[simp] private theorem topIm (q : Quaternion ℝ) : (symplecticTop q).im = q.imI := rfl
@[simp] private theorem botRe (q : Quaternion ℝ) : (symplecticBottom q).re = q.imJ := rfl
@[simp] private theorem botIm (q : Quaternion ℝ) : (symplecticBottom q).im = -q.imK := rfl

@[simp] private theorem realEntry_re (r : Fin 20) (i : Fin 6) :
    (physicalMeasurement r i).re = (measurementScale (physicalBasisIndex r))⁻¹ *
      realQuadratic (Mub6.Quaternionic.entries (physicalBasisIndex r) (physicalColumnIndex r) i).re := rfl
@[simp] private theorem realEntry_imI (r : Fin 20) (i : Fin 6) :
    (physicalMeasurement r i).imI = (measurementScale (physicalBasisIndex r))⁻¹ *
      realQuadratic (Mub6.Quaternionic.entries (physicalBasisIndex r) (physicalColumnIndex r) i).ii := rfl
@[simp] private theorem realEntry_imJ (r : Fin 20) (i : Fin 6) :
    (physicalMeasurement r i).imJ = (measurementScale (physicalBasisIndex r))⁻¹ *
      realQuadratic (Mub6.Quaternionic.entries (physicalBasisIndex r) (physicalColumnIndex r) i).jj := rfl
@[simp] private theorem realEntry_imK (r : Fin 20) (i : Fin 6) :
    (physicalMeasurement r i).imK = (measurementScale (physicalBasisIndex r))⁻¹ *
      realQuadratic (Mub6.Quaternionic.entries (physicalBasisIndex r) (physicalColumnIndex r) i).kk := rfl

private theorem exactBra_entry (r : Fin 20) (s : Bool) (j : Fin 12) :
    row r s (Real.sqrt 3 / 2) j =
      conj ((if s then ketTwo else ketOne) (physicalMeasurement r) (finSumFinEquiv.symm j)) := by
  change val _ (coeff r s j) = _
  generalize hj : (finSumFinEquiv.symm j : Fin 6 ⊕ Fin 6) = i
  cases i with
  | inl k =>
    cases s <;> by_cases h : (physicalBasisIndex r).val = 0 <;>
      apply Complex.ext <;>
      simp [coeff, hj, h, measurementScale, val, evalR, twice, neg,
        realQuadratic, ketTwo, ketOne] <;> ring
  | inr k =>
    cases s <;> by_cases h : (physicalBasisIndex r).val = 0 <;>
      apply Complex.ext <;>
      simp [coeff, hj, h, measurementScale, val, evalR, twice,
        realQuadratic, ketTwo, ketOne] <;> ring

private theorem row_sq (r : Fin 20) (s : Bool) (x : ℝ) :
    ‖row r s x‖ ^ 2 = ∑ j, ((constantSq (coeff r s j) : ℝ)/4 + (weight (coeff r s j) : ℝ)*x^2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  have h : (((coeff r s j).1.1 : ℝ) * (coeff r s j).1.2 +
      ((coeff r s j).2.1 : ℝ)*(coeff r s j).2.2) = 0 := by
    exact_mod_cast ((coefficient_receipt r s).2.2 j).1
  simp [row, val, evalR, Complex.sq_norm, Complex.normSq_apply, constantSq, weight]
  linear_combination x*h

private theorem row_norm (r : Fin 20) (s : Bool) (x : ℝ) (hx : x^2 ≤ 3/4) :
    ‖row r s x‖ ≤ Real.sqrt 6 := by
  have hb : (∑ j, ((constantSq (coeff r s j) : ℝ) + 3*(weight (coeff r s j) : ℝ))) ≤ 24 := by
    exact_mod_cast (coefficient_receipt r s).2.1
  have he := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin 12) _ =>
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (weight (coeff r s j) : ℝ) by
      simp [weight]; positivity))
  rw [← Real.sqrt_sq (norm_nonneg (row r s x))]
  apply Real.sqrt_le_sqrt
  rw [row_sq, Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  simp only [← Finset.sum_mul] at he ⊢
  linarith

private theorem row_diff_sq (r : Fin 20) (s : Bool) (x y : ℝ) :
    ‖row r s x - row r s y‖ ^ 2 = (∑ j, (weight (coeff r s j) : ℝ))*(x-y)^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp [row, val, evalR, Complex.sq_norm, Complex.normSq_apply, weight]
  ring

private theorem row_diff_norm (r : Fin 20) (s : Bool) :
    ‖row r s (Real.sqrt 3 / 2) - row r s cut‖ ≤ if r.val < 5 then 0 else 2/S := by
  have hb : (∑ j, (weight (coeff r s j) : ℝ)) ≤ (if r.val < 5 then 0 else 4 : ℝ) := by
    split <;> rename_i h <;> exact_mod_cast (by simpa [h] using (coefficient_receipt r s).1)
  have h := row_diff_sq r s (Real.sqrt 3 / 2) cut
  have hc := sq_le_sq₀ cut_bounds.1 (by norm_num : (0:ℝ) ≤ 1/S) |>.2 cut_bounds.2
  split <;> rename_i hr <;> simp [hr] at hb
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg (Real.sqrt 3 / 2 - cut))]
  · have hmul := mul_le_mul hb hc (sq_nonneg _) (by norm_num)
    norm_num [S] at hmul ⊢
    nlinarith

/-- Center the exterior products of the rounded measurement rows on the same
six trace entries as the original frame. -/
def roundedFrame : Matrix (Fin 20) MeasurementFrame.Pair12 ℂ := fun r p =>
  (MeasurementFrame.rowWeight r : ℂ) * coordinateWedge (roundedBra r false) (roundedBra r true) p -
    MeasurementFrame.traceEntry p

theorem roundedFrame_apply (r : Fin 20) (p : MeasurementFrame.Pair12) :
    roundedFrame r p = (MeasurementFrame.rowWeight r : ℂ) *
      (roundedBra r false p.1.1 * roundedBra r true p.1.2 -
        roundedBra r false p.1.2 * roundedBra r true p.1.1) - MeasurementFrame.traceEntry p := rfl

private theorem exterior_diff {n : ℕ} (a b a' b' : CVec (Fin n)) :
    ‖coordinateWedge a b - coordinateWedge a' b'‖ ≤ ‖a-a'‖*‖b‖ + ‖a'‖*‖b-b'‖ := by
  have h : coordinateWedge a b - coordinateWedge a' b' =
      coordinateWedge (a-a') b + coordinateWedge a' (b-b') := by
    ext p
    change coordinateWedge a b p - coordinateWedge a' b' p =
      coordinateWedge (a-a') b p + coordinateWedge a' (b-b') p
    simp [coordinateWedge]
    ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (coordinateWedge_norm_le ..) (coordinateWedge_norm_le ..))

private def plain (r : Fin 20) (x : ℝ) := coordinateWedge (row r false x) (row r true x)

private theorem physical_plain (r : Fin 20) (p : MeasurementFrame.Pair12) :
    MeasurementFrame.physicalCovector (physicalMeasurement r) p = plain r (Real.sqrt 3 / 2) p := by
  simp [MeasurementFrame.physicalCovector, MeasurementFrame.ketIndex, rayMinor, plain,
    coordinateWedge, exactBra_entry]

private theorem norm_plain (r : Fin 20) :
    ‖plain r (Real.sqrt 3 / 2) - plain r cut‖ ≤
      if r.val < 5 then 0 else 4*Real.sqrt 6/S := by
  have hs : (Real.sqrt 3 / 2)^2 = 3/4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : cut^2 ≤ 3/4 := by norm_num [cut, S]
  have he := exterior_diff (row r false (Real.sqrt 3/2)) (row r true (Real.sqrt 3/2))
    (row r false cut) (row r true cut)
  have ha := mul_le_mul (row_diff_norm r false) (row_norm r true _ hs.le) (norm_nonneg _)
    (show 0 ≤ (if r.val < 5 then 0 else 2/S : ℝ) by split <;> norm_num)
  have hb := mul_le_mul (row_norm r false _ hc) (row_diff_norm r true) (norm_nonneg _)
    (Real.sqrt_nonneg _)
  change ‖_ - _‖ ≤ _
  exact he.trans (by
    split <;> rename_i h <;> simp [h] at ha hb ⊢ <;> linarith)

private theorem row_frame_bound (r : Fin 20) :
    ‖toLp 2 (fun p => MeasurementFrame.frame r p - roundedFrame r p)‖ ≤
      if r.val < 5 then 0 else 4*Real.sqrt 6/S := by
  have he : toLp 2 (fun p => MeasurementFrame.frame r p - roundedFrame r p) =
      (MeasurementFrame.rowWeight r : ℂ) • (plain r (Real.sqrt 3 / 2) - plain r cut) := by
    ext p
    change MeasurementFrame.frame r p - roundedFrame r p =
      (MeasurementFrame.rowWeight r : ℂ) * (plain r (Real.sqrt 3 / 2) p - plain r cut p)
    simp only [MeasurementFrame.frame, roundedFrame, rounded_eq, physical_plain, plain]
    ring
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h := norm_plain r
  by_cases hr : r.val < 5
  · have hz : (physicalBasisIndex r).val = 0 := by change r.val/5 = 0; omega
    simp [MeasurementFrame.rowWeight, hz, hr] at h ⊢
    simp [h]
  · have hz : (physicalBasisIndex r).val ≠ 0 := by change r.val/5 ≠ 0; omega
    simpa [MeasurementFrame.rowWeight, hz, hr] using h

/-- For the fixed four bases, the Frobenius cost of replacing every exact
bra by the replay's Gaussian integers divided by S is at most 39/S. -/
theorem frame_rounding_bound :
    Real.sqrt (∑ r, ∑ p, ‖MeasurementFrame.frame r p - roundedFrame r p‖^2) ≤ 39 / S := by
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (if r.val < 5 then 0 else 4*Real.sqrt 6/S : ℝ) by
      split <;> positivity)).2 (row_frame_bound r))
  simp only [PiLp.norm_sq_eq_of_L2] at h
  have hs : (4*Real.sqrt 6/S)^2 = 96/S^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  calc
    _ ≤ ∑ r : Fin 20, (if r.val < 5 then 0 else 4*Real.sqrt 6/S)^2 := h
    _ ≤ _ := by norm_num [Fin.sum_univ_succ, hs, S]

open scoped Matrix.Norms.L2Operator in
/-- The induced Euclidean operator distance obeys the same rounding budget. -/
theorem frame_rounding_op_bound : ‖MeasurementFrame.frame - roundedFrame‖ ≤ 39 / S := by
  apply WitnessMatrixBounds.op_le_of_energy _ (by norm_num)
  exact (Real.sqrt_le_iff.mp frame_rounding_bound).2

#print axioms frame_rounding_op_bound
#print axioms roundedFrame_apply
#print axioms frame_rounding_bound

end
end MUBFullBridge.MeasurementFrameRounding
