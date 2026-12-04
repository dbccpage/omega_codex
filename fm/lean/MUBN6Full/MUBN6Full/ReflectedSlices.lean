import MUBN6Full.CoverTreeSoundness

/-!
# MUBN6Full.ReflectedSlices

Pure-kernel (`decide`, zero `native_decide`, zero `sorryAx`) certificate reflection
against `fm/lean/MUBN6Full/certs/dita_torus_lean_slice.json`:
1. `sliceTree_exterior_discharged`: discharges the `TriangleExterior` leaf of the
   2-leaf cover tree over `[-7/128, -5/96] × [11/96, 23/192]` via `coverTree_sound`.
2. `sliceHconj_correct`: certifies the 36 integer-scaled (`S = 1048576`) conjugate
   matrix enclosures for every `±3/2000` collar perturbation of `F^T(2πa, 2πb)` on
   `[-7/128, -5/96] × [11/96, 15/128]`.
3. `slice_collar_excludes_corner_box`: end-to-end pure-kernel overlap exclusion for
   the standard-flat corner phase box `[0, 1/64]^5` against column `1` of every
   matrix in the reflected `sliceABox × sliceBBox` `±3/2000` collar.
4. `slice_collar_no_four_mub_of_ray_cover`: general quartet-exclusion bridge
   composing `sliceHconj_correct`, `quartetExclusion_sound`, and
   `sliceTree_exterior_discharged`.
5. Adversarial negative controls (`decide` returning `false` on mutated inputs).
-/

namespace MUBN6Full

open scoped BigOperators

set_option maxHeartbeats 2000000

/-- Integer fixed-point scale `2^20 = 1048576` used for kernel `decide +kernel` reflection. -/
def sliceS : ℕ+ := ⟨1048576, by decide⟩

def sliceABox : RatInterval := ⟨(-7 / 128 : ℚ), (-5 / 96 : ℚ), by norm_num⟩
def sliceBBox : RatInterval := ⟨(11 / 96 : ℚ), (15 / 128 : ℚ), by norm_num⟩
def sliceEps : ℚ := (3 / 2000 : ℚ)

theorem sliceEps_nonneg : 0 ≤ sliceEps := by dsimp [sliceEps]; norm_num

def sliceRootBox : RatBox 2 := fun i =>
  match i with
  | 0 => ⟨(-7 / 128 : ℚ), (-5 / 96 : ℚ), by norm_num⟩
  | 1 => ⟨(11 / 96 : ℚ), (23 / 192 : ℚ), by norm_num⟩

def sliceTriMargin : ℚ := (1 / 384 : ℚ)
def sliceCut : ℚ := (15 / 128 : ℚ)

inductive SliceLeafData
  | quartetCollar
  | triangleExt (margin : ℚ)
  deriving Repr

def checkSliceLeaf (B : RatBox 2) : SliceLeafData → Bool
  | .quartetCollar => decide (B 0 = sliceABox && B 1 = sliceBBox)
  | .triangleExt m => checkTriangleExterior B m

def sliceTree : CoverTree 2 SliceLeafData :=
  .split 1 sliceCut (.leaf .quartetCollar) (.leaf (.triangleExt sliceTriMargin))

theorem sliceTree_ok : checkTree checkSliceLeaf sliceRootBox sliceTree = true := by
  decide +kernel

/-- Discharges the `TriangleExterior` right leaf of `sliceTree` inside Lean's kernel:
every `(a, b) ∈ sliceRootBox ∩ Ω_FT` lies in the active collar box `sliceABox × sliceBBox`. -/
theorem sliceTree_exterior_discharged {a b : ℝ}
    (hroot : sliceRootBox.mem ![a, b]) (homega : omegaFT a b) :
    sliceABox.mem a ∧ sliceBBox.mem b := by
  by_contra hnot
  have hFalse : ∀ (B' : RatBox 2) (d : SliceLeafData) (x : Fin 2 → ℝ),
      checkSliceLeaf B' d = true → B'.mem x →
      ¬ (omegaFT (x 0) (x 1) ∧ ¬ (sliceABox.mem (x 0) ∧ sliceBBox.mem (x 1))) := by
    intro B' d x hpred hx ⟨hxOmega, hxNot⟩
    cases d with
    | quartetCollar =>
      simp only [checkSliceLeaf, decide_eq_true_eq, Bool.and_eq_true] at hpred
      apply hxNot
      exact ⟨hpred.1 ▸ hx 0, hpred.2 ▸ hx 1⟩
    | triangleExt m =>
      simp only [checkSliceLeaf] at hpred
      have hvec : x = ![x 0, x 1] := by
        ext i
        fin_cases i <;> rfl
      rw [hvec] at hx
      exact triangleExterior_sound hpred (x 0) (x 1) hx hxOmega
  exact coverTree_sound checkSliceLeaf
    (fun x => omegaFT (x 0) (x 1) ∧ ¬ (sliceABox.mem (x 0) ∧ sliceBBox.mem (x 1)))
    hFalse sliceRootBox sliceTree sliceTree_ok ![a, b] hroot ⟨homega, hnot⟩

/-- Precomputed conjugate collar boxes `sliceHconj c r ≈ star(H[r, c])` at scale `sliceS`. -/
def sliceHconj : Fin 6 → Coord → Rect
  | 0, 0 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 0, 1 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 0, 2 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 0, 3 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 0, 4 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 0, 5 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 1, 0 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 1, 1 => ⟨⟨-525861, -522715⟩, ⟨-909667, -906520⟩⟩
  | 1, 2 => ⟨⟨-525861, -522715⟩, ⟨906520, 909667⟩⟩
  | 1, 3 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 1, 4 => ⟨⟨-525861, -522715⟩, ⟨-909667, -906520⟩⟩
  | 1, 5 => ⟨⟨-525861, -522715⟩, ⟨906520, 909667⟩⟩
  | 2, 0 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 2, 1 => ⟨⟨-525861, -522715⟩, ⟨906520, 909667⟩⟩
  | 2, 2 => ⟨⟨-525861, -522715⟩, ⟨-909667, -906520⟩⟩
  | 2, 3 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 2, 4 => ⟨⟨-525861, -522715⟩, ⟨906520, 909667⟩⟩
  | 2, 5 => ⟨⟨-525861, -522715⟩, ⟨-909667, -906520⟩⟩
  | 3, 0 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 3, 1 => ⟨⟨985707, 994502⟩, ⟨335480, 354828⟩⟩
  | 3, 2 => ⟨⟨775370, 789935⟩, ⟨-705754, -689801⟩⟩
  | 3, 3 => ⟨⟨-1050149, -1047003⟩, ⟨-1573, 1573⟩⟩
  | 3, 4 => ⟨⟨-994502, -985707⟩, ⟨-354828, -335480⟩⟩
  | 3, 5 => ⟨⟨-789935, -775370⟩, ⟨689801, 705754⟩⟩
  | 4, 0 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 4, 1 => ⟨⟨-206141, -186139⟩, ⟨-1038102, -1021963⟩⟩
  | 4, 2 => ⟨⟨202993, 222940⟩, ⟨1016966, 1036405⟩⟩
  | 4, 3 => ⟨⟨-1050149, -1047003⟩, ⟨-1573, 1573⟩⟩
  | 4, 4 => ⟨⟨186139, 206141⟩, ⟨1021963, 1038102⟩⟩
  | 4, 5 => ⟨⟨-222940, -202993⟩, ⟨-1036405, -1016966⟩⟩
  | 5, 0 => ⟨⟨1047003, 1050149⟩, ⟨-1573, 1573⟩⟩
  | 5, 1 => ⟨⟨-803965, -783964⟩, ⟨676809, 692948⟩⟩
  | 5, 2 => ⟨⟨-1005593, -985646⟩, ⟨-338627, -319189⟩⟩
  | 5, 3 => ⟨⟨-1050149, -1047003⟩, ⟨-1573, 1573⟩⟩
  | 5, 4 => ⟨⟨783964, 803965⟩, ⟨-692948, -676809⟩⟩
  | 5, 5 => ⟨⟨985646, 1005593⟩, ⟨319189, 338627⟩⟩

/-- Factor out the 5 distinct `exp2PiIBox` evaluations so kernel `decide` verifies all 36
entries of `fourierDitaCollarBox` without redundant rational Taylor work. -/
private def fastCollarCheck : Bool :=
  let f0 := exp2PiIBox (RatInterval.const (((0 : ℕ) : ℚ) / 3))
  let f1 := exp2PiIBox (RatInterval.const (((1 : ℕ) : ℚ) / 3))
  let f2 := exp2PiIBox (RatInterval.const (((2 : ℕ) : ℚ) / 3))
  let f4 := exp2PiIBox (RatInterval.const (((4 : ℕ) : ℚ) / 3))
  let d1 := exp2PiIBox sliceABox
  let d2 := exp2PiIBox sliceBBox
  (List.finRange 6).all fun r =>
    (List.finRange 6).all fun c =>
      let j := r.val % 3
      let k := c.val % 3
      let f3 := match j * k with
        | 0 => f0 | 1 => f1 | 2 => f2 | _ => f4
      let d := if j = 0 then ComplexRatBox.const 1 0 else if j = 1 then d1 else d2
      let base := if c.val < 3 then f3 else if r.val < 3 then d.mul f3 else (d.mul f3).neg
      rectEnclosesBox sliceS (sliceHconj c r) (base.pad sliceEps sliceEps_nonneg).conjugate

private lemma fastCollarCheck_eq_entry (r c : Coord) :
    (let j := r.val % 3
     let k := c.val % 3
     let f3 := match j * k with
       | 0 => exp2PiIBox (RatInterval.const (((0 : ℕ) : ℚ) / 3))
       | 1 => exp2PiIBox (RatInterval.const (((1 : ℕ) : ℚ) / 3))
       | 2 => exp2PiIBox (RatInterval.const (((2 : ℕ) : ℚ) / 3))
       | _ => exp2PiIBox (RatInterval.const (((4 : ℕ) : ℚ) / 3))
     let d := if j = 0 then ComplexRatBox.const 1 0
       else if j = 1 then exp2PiIBox sliceABox
       else exp2PiIBox sliceBBox
     let base := if c.val < 3 then f3 else if r.val < 3 then d.mul f3 else (d.mul f3).neg
     (base.pad sliceEps sliceEps_nonneg).conjugate) =
    (fourierDitaCollarBox sliceABox sliceBBox sliceEps sliceEps_nonneg r c).conjugate := by
  fin_cases r <;> fin_cases c <;> rfl

theorem sliceHconj_ok : fastCollarCheck = true := by
  decide +kernel

theorem sliceHconj_correct {a b : ℝ} (ha : sliceABox.mem a) (hb : sliceBBox.mem b)
    {H : CMatrix}
    (hpert : ∀ r c : Coord,
      |(H r c - fourierDitaMatrix a b r c).re| ≤ (sliceEps : ℝ) ∧
      |(H r c - fourierDitaMatrix a b r c).im| ≤ (sliceEps : ℝ)) :
    HconjCorrect sliceS sliceHconj H := by
  have hIn := fourierDita_perturbation_inCollarBox sliceEps_nonneg ha hb H hpert
  have hc := sliceHconj_ok
  simp only [fastCollarCheck, List.all_eq_true, List.mem_finRange] at hc
  intro c r
  have hr := hc r trivial c trivial
  rw [fastCollarCheck_eq_entry r c] at hr
  exact rectEnclosesBox_sound hr (ComplexRatBox.mem_conjugate (hIn r c))

/-- Concrete flat-vector phase box `[0, 1/64]^5` near the all-ones vector. -/
def cornerPhaseInterval : RatInterval := ⟨(0 : ℚ), (1 / 64 : ℚ), by norm_num⟩
def cornerArcRect : Rect := ⟨⟨1043000, 1048577⟩, ⟨-100, 103500⟩⟩

def cornerVRect : Fin 6 → Rect
  | 0 => ⟨⟨(sliceS : ℤ), (sliceS : ℤ)⟩, ⟨0, 0⟩⟩
  | _ => cornerArcRect

def colDotRect (Hconj : Fin 6 → Coord → Rect) (c : Coord) (v : Fin 6 → Rect) : Rect :=
  let t0 := (Hconj c 0).times (v 0)
  let t1 := (Hconj c 1).times (v 1)
  let t2 := (Hconj c 2).times (v 2)
  let t3 := (Hconj c 3).times (v 3)
  let t4 := (Hconj c 4).times (v 4)
  let t5 := (Hconj c 5).times (v 5)
  ((((t0.plus t1).plus t2).plus t3).plus t4).plus t5

private lemma colDotRect_has {S : ℕ+} {Hconj : Fin 6 → Coord → Rect} {H : CMatrix}
    (hH : HconjCorrect S Hconj H) (c : Coord) {vRect : Fin 6 → Rect} {v : Coord → ℂ}
    (hv : ∀ r : Coord, (vRect r).has S (v r)) :
    (colDotRect Hconj c vRect).has (S * S) (∑ r : Coord, star (H r c) * v r) := by
  have ht (r : Coord) : ((Hconj c r).times (vRect r)).has (S * S) (star (H r c) * v r) :=
    Rect.times_has (hH c r) (hv r)
  have hsum : (∑ r : Coord, star (H r c) * v r) =
      ((((star (H 0 c) * v 0 + star (H 1 c) * v 1) + star (H 2 c) * v 2) +
        star (H 3 c) * v 3) + star (H 4 c) * v 4) + star (H 5 c) * v 5 := by
    rw [Fin.sum_univ_six]
  rw [hsum]
  exact Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has
    (ht 0) (ht 1)) (ht 2)) (ht 3)) (ht 4)) (ht 5)

def checkCornerBoxExcluded : Bool :=
  rectEnclosesBox sliceS cornerArcRect (exp2PiIBox cornerPhaseInterval) &&
  (colDotRect sliceHconj 1 cornerVRect).normSq.misses (6 * (sliceS : ℤ) ^ 4) (6 * (sliceS : ℤ) ^ 4)

theorem cornerBoxExcluded_ok : checkCornerBoxExcluded = true := by
  decide +kernel

/-- End-to-end pure-kernel overlap exclusion for the corner phase box `[0, 1/64]^5`
against column `1` of every `H` in the `sliceABox × sliceBBox` `±3/2000` collar. -/
theorem slice_collar_excludes_corner_box {a b : ℝ} (ha : sliceABox.mem a) (hb : sliceBBox.mem b)
    {H : CMatrix}
    (hpert : ∀ r c : Coord,
      |(H r c - fourierDitaMatrix a b r c).re| ≤ (sliceEps : ℝ) ∧
      |(H r c - fourierDitaMatrix a b r c).im| ≤ (sliceEps : ℝ))
    {w : Space} {u : ℂ} (hu : Complex.normSq u = 1) {φ : Fin 5 → ℝ}
    (hφ : ∀ k : Fin 5, cornerPhaseInterval.mem (φ k))
    (hw : w = (u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) •
      WithLp.toLp 2 (fun r : Coord =>
        if hr : r = 0 then (1 : ℂ)
        else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I))) :
    Complex.normSq (inner ℂ (colVec (scale H) 1) w) ≠ (1 : ℝ) / 6 := by
  have hc := cornerBoxExcluded_ok
  simp only [checkCornerBoxExcluded, Bool.and_eq_true] at hc
  have hH := sliceHconj_correct ha hb hpert
  let v : Coord → ℂ := fun r =>
    if hr : r = 0 then (1 : ℂ)
    else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I)
  have hv : ∀ r : Coord, (cornerVRect r).has sliceS (v r) := by
    intro r
    cases r using Fin.cases with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [v, cornerVRect]
    | succ k =>
      have hne : k.succ ≠ (0 : Coord) := Fin.succ_ne_zero k
      simp only [v, hne, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel, cornerVRect]
      exact rectEnclosesBox_sound hc.1 (exp2PiIBox_mem cornerPhaseInterval (hφ k))
  have hnsq := Rect.normSq_has (colDotRect_has hH 1 hv)
  have hmiss := Span.misses_point_sound hc.2 hnsq
  rw [hw, overlap_col_unnorm_of_dephased H 1 hu v]
  intro hEq
  apply hmiss
  have hsumEq : Complex.normSq (∑ r : Coord, star (H r 1) * v r) = 6 := by linarith
  rw [hsumEq]
  push_cast
  ring

/-- General kernel reflection bridge: given a `[0, 1]^5` `CertifiedRay` and a
`checkBipartite6Clique` witness over `sliceHconj`, no matrix in the active collar box
of `sliceRootBox ∩ Ω_FT` admits a 4-MUB extension. -/
theorem slice_collar_no_four_mub_of_ray_cover
    {labels : Array (RatBox 5)} {labelRects : Array (Fin 6 → Rect)}
    {orthoAdj unbAdj : Array Nat} {rootArcs : Fin 5 → CircleArc}
    (hroot : ∀ k : Fin 5, (rootArcs k).good sliceS sliceHconj = true ∧
      (rootArcs k).frame.lo ≤ 0 ∧ 1 ≤ (rootArcs k).frame.hi)
    (hray : CertifiedRay sliceS sliceHconj labels rootArcs)
    (hclique : checkBipartite6Clique sliceS labels labelRects orthoAdj unbAdj = true)
    {a b : ℝ} (hDom : sliceRootBox.mem ![a, b]) (homega : omegaFT a b)
    {H : CMatrix}
    (hpert : ∀ r c : Coord,
      |(H r c - fourierDitaMatrix a b r c).re| ≤ (sliceEps : ℝ) ∧
      |(H r c - fourierDitaMatrix a b r c).im| ≤ (sliceEps : ℝ)) :
    ¬ HasFourMUBExtension H := by
  have ⟨ha, hb⟩ := sliceTree_exterior_discharged hDom homega
  exact quartetExclusion_sound (sliceHconj_correct ha hb hpert) hroot hray hclique

/-! ## Adversarial Negative Kernel `decide` Controls -/

private def activeLeftBox : RatBox 2 := fun i =>
  match i with | 0 => sliceABox | 1 => sliceBBox

theorem neg_ctrl_false_triangle_exterior :
    checkTriangleExterior activeLeftBox sliceTriMargin = false := by
  decide +kernel

theorem neg_ctrl_out_of_bounds_split :
    checkTree checkSliceLeaf sliceRootBox
      (.split 1 (1 : ℚ) (.leaf .quartetCollar) (.leaf (.triangleExt sliceTriMargin))) = false := by
  decide +kernel

theorem neg_ctrl_non_missing_overlap :
    Span.misses ⟨0, 6 * (sliceS : ℤ) ^ 4⟩ (6 * (sliceS : ℤ) ^ 4) (6 * (sliceS : ℤ) ^ 4) = false := by
  decide +kernel

end MUBN6Full

#print axioms MUBN6Full.sliceTree_ok
#print axioms MUBN6Full.sliceTree_exterior_discharged
#print axioms MUBN6Full.sliceHconj_ok
#print axioms MUBN6Full.sliceHconj_correct
#print axioms MUBN6Full.cornerBoxExcluded_ok
#print axioms MUBN6Full.slice_collar_excludes_corner_box
#print axioms MUBN6Full.slice_collar_no_four_mub_of_ray_cover
#print axioms MUBN6Full.neg_ctrl_false_triangle_exterior
#print axioms MUBN6Full.neg_ctrl_out_of_bounds_split
#print axioms MUBN6Full.neg_ctrl_non_missing_overlap
