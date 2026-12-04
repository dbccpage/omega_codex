import MUBFullBridge.SingleRoundMeasurements
import MUBFullBridge.TraceRoundFromTable
import MUBFullBridge.PhysicalKernelCoordinates

/-! The twenty-row compact table rounds after matrix multiplication and each
two-by-two minor. Cauchy–Binet identifies its unrounded numerator with the
rounded measurement frame acting on the exterior square of W. -/
namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence CompactCover WitnessMatrixBounds ExteriorPerturbation MeasurementFrameRounding

private def measurementMinor (l : Nat) (p : Pair 12) : Gauss :=
  minor (measurement (2*l) p.val.1) (measurement (2*l) p.val.2)
    (measurement (2*l+1) p.val.1) (measurement (2*l+1) p.val.2)

private def columnDot (w : Dense) (row : Nat) (col : Fin 8) : Gauss :=
  ∑ i : Fin 12, Gauss.mul (measurement row i) (gridW w i col)

private def projected (w : Dense) (l : Nat) (p : Pair 8) : Gauss :=
  minor (columnDot w (2*l) p.val.1) (columnDot w (2*l) p.val.2)
    (columnDot w (2*l+1) p.val.1) (columnDot w (2*l+1) p.val.2)

private theorem point_inj {a b : Gauss} (h : point a = point b) : a = b := by
  apply Prod.ext
  · have hr : (a.1:ℝ) = (b.1:ℝ) := congrArg Complex.re h
    exact_mod_cast hr
  · have hi : (a.2:ℝ) = (b.2:ℝ) := congrArg Complex.im h
    exact_mod_cast hi

private theorem minor_point (a b c d : Gauss) : point (minor a b c d) =
    point a*point d - point b*point c := by
  change point (Gauss.mul a d - Gauss.mul b c) = _
  rw [point_sub,point_mul,point_mul]

private theorem projected_dot (w : Dense) (l : Nat) (p : Pair 8) :
    point (projected w l p) = ∑ q : Pair 12, point (measurementMinor l q) * point (wedgeW w q p) := by
  simp only [projected,columnDot,minor_point,point_sum,point_mul,measurementMinor,wedgeW]
  refine (QuaternionicBridge.minor_contraction (fun i => point (measurement (2*l) i))
    (fun i => point (measurement (2*l+1) i)) (fun i => point (gridW w i p.val.1))
    (fun i => point (gridW w i p.val.2))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem coordinate_trace : ∀ q : Pair 12,
    (∑ l : Fin 6, measurementMinor l.val q) = Gauss.times (scale^2) (traceMask 0 q) := by
  decide +kernel

private theorem frame_contraction (w : Dense) (r : Fin 20) (p : Pair 8) :
    Gauss.sub (Gauss.times (weightInt r) (projected w (6*(r.val/5)+r.val%5) p))
      (∑ l : Fin 6, projected w l.val p) = hRaw w r p := by
  apply point_inj
  change point (Gauss.times _ _ - _) = point (∑ q : Pair 12, Gauss.mul (frameNumerator r q) (wedgeW w q p))
  rw [point_sub,point_times,projected_dot,point_sum,point_sum]
  simp_rw [projected_dot,point_mul]
  rw [Finset.mul_sum,Finset.sum_comm (f := fun (l : Fin 6) (q : Pair 12) =>
    point (measurementMinor l.val q) * point (wedgeW w q p)),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_mul,← point_sum,coordinate_trace]
  change _ = point (Gauss.times _ (measurementMinor _ q) - Gauss.times _ _) * _
  rw [point_sub,point_times,point_times]
  ring

private theorem index_lt_28 : ∀ p : Pair 8, pairIndex p < 28 := by decide +kernel

private theorem pair_lookup : ∀ p : Pair 8,
    wedgePairs[pairIndex p]? = some (p.val.1.val,p.val.2.val) := by decide +kernel

private theorem measurement_num_grid (w : Dense) (wn : w.cols=8) (r : Fin 20) (p : Pair 8) :
    measurementNumerator w r.val (pairIndex p) = hRaw w r p := by
  let c := (Dense.table 48 12 measurement).product w
  let ms := Dense.table 24 28 fun l k =>
    let (i,j) := wedgePairs[k]?.getD (0,0)
    Gauss.sub (Gauss.mul (c.get (2*l) i) (c.get (2*l+1) j))
      (Gauss.mul (c.get (2*l) j) (c.get (2*l+1) i))
  have hc (i : Nat) (hi : i < 48) (j : Fin 8) : c.get i j = columnDot w i j := by
    change (Dense.table 48 w.cols fun a b => Gauss.sum 12 fun k =>
      Gauss.mul ((Dense.table 48 12 measurement).get a k) (w.get k b)).get i j.val = _
    rw [Dense.get_table _ hi (by simpa only [wn] using j.isLt),gauss_sum_fin]
    apply Finset.sum_congr rfl
    intro k _
    rw [Dense.get_table _ hi k.isLt]
    rfl
  have hm (l : Nat) (hl : l<24) : ms.get l (pairIndex p) = projected w l p := by
    dsimp only [ms]
    rw [Dense.get_table _ hl (index_lt_28 p),pair_lookup]
    change minor (c.get (2*l) p.val.1) (c.get (2*l) p.val.2)
      (c.get (2*l+1) p.val.1) (c.get (2*l+1) p.val.2) = _
    rw [hc _ (by omega),hc _ (by omega),hc _ (by omega),hc _ (by omega)]
    rfl
  let ix := 6*(r.val/5)+ r.val%5
  change Gauss.sub (if r.val/5 == 0 then Gauss.times 6 (ms.get ix (pairIndex p))
    else ms.get ix (pairIndex p))
    (((List.range 28).map (fun k => Gauss.sum 6 (fun l => ms.get l k))).getD (pairIndex p) (0,0)) = _
  have hix : ix < 24 := by dsimp [ix]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (index_lt_28 p)]
  change Gauss.sub _ (Gauss.sum 6 (fun l => ms.get l (pairIndex p))) = _
  rw [gauss_sum_fin,hm ix hix]
  simp_rw [show ∀ k : Fin 6, ms.get k.val (pairIndex p) = projected w k.val p from fun k => hm k.val (by omega)]
  rw [← frame_contraction w r p]
  by_cases h : r.val/5=0 <;> simp [h,weightInt,ix,Gauss.times]

/-- The constructor’s single rounding supplies the 20-by-28 comparison without
an additional per-cell multiplication of the exterior matrices. -/
theorem measurementRoundCheck_of_table (p : Payload) (h : p.measurementsCheck = true)
    (wn : p.w.cols=8) (nr : p.h20.rows=20) (nc : p.h20.cols=28) :
    measurementRoundCheck p = true := by
  apply checked_of_rounded _ _ (by decide) (by decide +kernel) _ _
  intro i j
  have hj := index_lt_28 j
  have he := Payload.measurement_entry h i.isLt hj (by simpa only [nr] using i.isLt) (by simpa only [nc] using hj)
  exact he.trans (congrArg (fun z => Gauss.rounded z (scale^3)) (measurement_num_grid p.w wn i j))

end MUBFullBridge.SingleRoundWitness
