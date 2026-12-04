import MUBN6Full.IntervalSoundness

/-!
# MUBN6Full.CoverTreeSoundness

Generic zero-gap `CoverTree` soundness (`coverTree_sound`), `TriangleExterior` soundness
(`triangleExterior_sound`), `fourierDitaCollarBox` and `HasFourMUBExtension`, precomputed 1D
`CircleArc` / `CircleFrame` table verification, 5D `RayPlan` / `CertifiedRay` cover soundness,
bipartite 6-clique graph exclusion (`checkBipartite6Clique`), and the combined
`quartetExclusion_sound` theorem.
-/

namespace MUBN6Full

open scoped BigOperators

noncomputable section

/-! ## Generic `RatBox` and Zero-Gap `CoverTree` Soundness -/

abbrev RatBox (k : ℕ) := Fin k → RatInterval

namespace RatBox

def mem {k : ℕ} (x : Fin k → ℝ) (B : RatBox k) : Prop :=
  ∀ i : Fin k, (B i).mem (x i)

def set {k : ℕ} (B : RatBox k) (d : Fin k) (I : RatInterval) : RatBox k :=
  fun i => if i = d then I else B i

theorem mem_set_left {k : ℕ} {B : RatBox k} {d : Fin k} {cut : ℚ}
    (hlt : (B d).lo < cut) {x : Fin k → ℝ} (hx : B.mem x) (hxd : x d ≤ (cut : ℝ)) :
    (B.set d ⟨(B d).lo, cut, le_of_lt hlt⟩).mem x := by
  intro i
  by_cases hi : i = d
  · subst hi
    simp only [set, ↓reduceIte]
    exact ⟨(hx i).1, hxd⟩
  · simpa [set, hi] using hx i

theorem mem_set_right {k : ℕ} {B : RatBox k} {d : Fin k} {cut : ℚ}
    (hlt : cut < (B d).hi) {x : Fin k → ℝ} (hx : B.mem x) (hxd : (cut : ℝ) ≤ x d) :
    (B.set d ⟨cut, (B d).hi, le_of_lt hlt⟩).mem x := by
  intro i
  by_cases hi : i = d
  · subst hi
    simp only [set, ↓reduceIte]
    exact ⟨hxd, (hx i).2⟩
  · simpa [set, hi] using hx i

end RatBox

/-- Recursive binary-split cover tree over a `k`-dimensional compact rational box. -/
inductive CoverTree (k : ℕ) (LeafData : Type)
  | leaf (data : LeafData)
  | split (dim : Fin k) (cut : ℚ) (left right : CoverTree k LeafData)
  deriving Repr

/-- Zero-gap recursive tree verifier: every split strictly partitions `(lo, hi)` at `cut`. -/
def checkTree {k : ℕ} {LeafData : Type} (pred : RatBox k → LeafData → Bool) :
    RatBox k → CoverTree k LeafData → Bool
  | B, .leaf data => pred B data
  | B, .split dim cut left right =>
    if h : (B dim).lo < cut ∧ cut < (B dim).hi then
      let BLeft := B.set dim ⟨(B dim).lo, cut, le_of_lt h.1⟩
      let BRight := B.set dim ⟨cut, (B dim).hi, le_of_lt h.2⟩
      checkTree pred BLeft left && checkTree pred BRight right
    else
      false

/-- Zero-gap topological gluing: if `checkTree pred B t = true` and `pred` refutes `P` on each
leaf box, then `¬ P x` for every `x ∈ B`. -/
theorem coverTree_sound {k : ℕ} {LeafData : Type}
    (pred : RatBox k → LeafData → Bool) (P : (Fin k → ℝ) → Prop)
    (hleaf : ∀ B' d x, pred B' d = true → B'.mem x → ¬ P x) :
    ∀ (B : RatBox k) (t : CoverTree k LeafData),
      checkTree pred B t = true → ∀ x, B.mem x → ¬ P x
  | B, .leaf data, ht, x, hx => hleaf B data x ht hx
  | B, .split dim cut left right, ht, x, hx => by
    simp only [checkTree] at ht
    split_ifs at ht with hcut
    simp only [Bool.and_eq_true] at ht
    cases le_total (x dim) (cut : ℝ) with
    | inl hle =>
      exact coverTree_sound pred P hleaf _ left ht.1 x
        (RatBox.mem_set_left hcut.1 hx hle)
    | inr hge =>
      exact coverTree_sound pred P hleaf _ right ht.2 x
        (RatBox.mem_set_right hcut.2 hx hge)

/-! ## `TriangleExterior` Soundness (`Ω_FT`) -/

/-- Fundamental triangle `Ω_FT` of the Fourier–Diţă torus in cycles `(a, b)`. -/
def omegaFT (a b : ℝ) : Prop :=
  a ≤ 0 ∧ 0 ≤ a + b ∧ b - a ≤ (1 : ℝ) / 6

/-- Computable strict exterior certificate check for a 2D rational box against `Ω_FT`. -/
def checkTriangleExterior (B : RatBox 2) (margin : ℚ) : Bool :=
  decide (0 < margin &&
    (-(B 0).hi - (B 1).hi ≥ margin ||
     (B 1).lo - (B 0).hi - 1 / 6 ≥ margin ||
     (B 0).lo ≥ margin))

theorem triangleExterior_sound {B : RatBox 2} {margin : ℚ}
    (hcheck : checkTriangleExterior B margin = true) :
    ∀ a b : ℝ, B.mem ![a, b] → ¬ omegaFT a b := by
  intro a b hab homega
  simp only [checkTriangleExterior, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  have hm : (0 : ℝ) < (margin : ℝ) := by exact_mod_cast hcheck.1
  have ha := hab 0
  have hb := hab 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RatInterval.mem] at ha hb
  rcases hcheck.2 with (h1 | h2) | h3
  · have h1R : (margin : ℝ) ≤ -((B 0).hi : ℝ) - ((B 1).hi : ℝ) := by exact_mod_cast h1
    linarith [homega.2.1]
  · change margin ≤ (B 1).lo - (B 0).hi - 1 / 6 at h2
    rw [← Rat.cast_le (K := ℝ)] at h2
    push_cast at h2
    linarith [homega.2.2]
  · have h3R : (margin : ℝ) ≤ ((B 0).lo : ℝ) := by exact_mod_cast h3
    linarith [homega.1]

/-! ## Fourier–Diţă Family, Collar Box, and 4-MUB Extension -/

/-- Exact transposed Fourier–Diţă family `F^T(2π a, 2π b)` matching `hadamard.rs`. -/
def fourierDitaMatrix (a b : ℝ) : CMatrix :=
  fun r c =>
    let j : ℕ := r.val % 3
    let k : ℕ := c.val % 3
    let f3 : ℂ := Complex.exp (2 * Real.pi * (((j * k : ℕ) : ℝ) / 3) * Complex.I)
    let d : ℂ := if j = 0 then 1 else if j = 1 then Complex.exp (2 * Real.pi * a * Complex.I)
      else Complex.exp (2 * Real.pi * b * Complex.I)
    if c.val < 3 then f3
    else if r.val < 3 then d * f3
    else -(d * f3)

/-- Rational interval box enclosing the `L^∞` tubular collar `H(aBox, bBox, eps)` around
`fourierDitaMatrix a b` for `a ∈ aBox`, `b ∈ bBox`. -/
def fourierDitaCollarBox (aBox bBox : RatInterval) (eps : ℚ) (heps : 0 ≤ eps := by decide) :
    Coord → Coord → ComplexRatBox :=
  fun r c =>
    let j : ℕ := r.val % 3
    let k : ℕ := c.val % 3
    let f3 : ComplexRatBox := exp2PiIBox (RatInterval.const (((j * k : ℕ) : ℚ) / 3))
    let d : ComplexRatBox :=
      if j = 0 then ComplexRatBox.const 1 0
      else if j = 1 then exp2PiIBox aBox
      else exp2PiIBox bBox
    let base : ComplexRatBox :=
      if c.val < 3 then f3
      else if r.val < 3 then d.mul f3
      else (d.mul f3).neg
    base.pad eps heps

/-- Membership of a concrete matrix `H` inside the tubular collar box. -/
def InCollarBox (aBox bBox : RatInterval) (eps : ℚ) (heps : 0 ≤ eps) (H : CMatrix) : Prop :=
  ∀ r c : Coord, (fourierDitaCollarBox aBox bBox eps heps r c).mem (H r c)

/-- Any entrywise `L^∞` perturbation `|Δre|, |Δim| ≤ eps` around `fourierDitaMatrix a b`
with `(a, b) ∈ aBox × bBox` lies in `InCollarBox aBox bBox eps`. -/
theorem fourierDita_perturbation_inCollarBox {aBox bBox : RatInterval} {eps : ℚ}
    (heps : 0 ≤ eps) {a b : ℝ} (ha : aBox.mem a) (hb : bBox.mem b) (H : CMatrix)
    (hpert : ∀ r c : Coord,
      |(H r c - fourierDitaMatrix a b r c).re| ≤ (eps : ℝ) ∧
      |(H r c - fourierDitaMatrix a b r c).im| ≤ (eps : ℝ)) :
    InCollarBox aBox bBox eps heps H := by
  intro r c
  let j : ℕ := r.val % 3
  let k : ℕ := c.val % 3
  let f3Box : ComplexRatBox := exp2PiIBox (RatInterval.const (((j * k : ℕ) : ℚ) / 3))
  have hf3 : f3Box.mem (Complex.exp (2 * Real.pi * (((j * k : ℕ) : ℝ) / 3) * Complex.I)) := by
    have hm := RatInterval.mem_const (q := (((j * k : ℕ) : ℚ) / 3))
    have hmem := exp2PiIBox_mem (RatInterval.const (((j * k : ℕ) : ℚ) / 3)) hm
    simpa [f3Box] using hmem
  let dBox : ComplexRatBox :=
    if j = 0 then ComplexRatBox.const 1 0
    else if j = 1 then exp2PiIBox aBox
    else exp2PiIBox bBox
  let dVal : ℂ := if j = 0 then 1 else if j = 1 then Complex.exp (2 * Real.pi * a * Complex.I)
    else Complex.exp (2 * Real.pi * b * Complex.I)
  have hd : dBox.mem dVal := by
    by_cases hj0 : j = 0
    · simp only [dBox, dVal, hj0, ↓reduceIte]
      simpa using (ComplexRatBox.mem_const (r := 1) (i := 0))
    · by_cases hj1 : j = 1
      · simp only [dBox, dVal, hj1, ↓reduceIte]
        exact exp2PiIBox_mem aBox ha
      · simp only [dBox, dVal, hj0, hj1, ↓reduceIte]
        exact exp2PiIBox_mem bBox hb
  have hbase : (if c.val < 3 then f3Box
      else if r.val < 3 then dBox.mul f3Box
      else (dBox.mul f3Box).neg).mem (fourierDitaMatrix a b r c) := by
    by_cases hc : c.val < 3
    · simp only [fourierDitaMatrix, hc, ↓reduceIte]; exact hf3
    · by_cases hr : r.val < 3
      · simp only [fourierDitaMatrix, hc, hr, ↓reduceIte]
        exact ComplexRatBox.mem_mul hd hf3
      · simp only [fourierDitaMatrix, hc, hr, ↓reduceIte]
        exact ComplexRatBox.mem_neg (ComplexRatBox.mem_mul hd hf3)
  have hH : H r c = fourierDitaMatrix a b r c + (H r c - fourierDitaMatrix a b r c) := by ring
  rw [hH]
  exact ComplexRatBox.mem_pad heps hbase (hpert r c).1 (hpert r c).2

/-- Existence of a 4-MUB extension `{stdBasis, scale H, B3, B4}`. -/
def HasFourMUBExtension (H : CMatrix) : Prop :=
  ∃ B3 B4 : Coord → Space,
    Orthonormal ℂ B3 ∧
    Orthonormal ℂ B4 ∧
    (∀ i j : Coord, Complex.normSq (inner ℂ (stdBasis i) (B3 j)) = (1 : ℝ) / 6) ∧
    (∀ i j : Coord, Complex.normSq (inner ℂ (stdBasis i) (B4 j)) = (1 : ℝ) / 6) ∧
    (∀ i j : Coord, Complex.normSq (inner ℂ (colVec (scale H) i) (B3 j)) = (1 : ℝ) / 6) ∧
    (∀ i j : Coord, Complex.normSq (inner ℂ (colVec (scale H) i) (B4 j)) = (1 : ℝ) / 6) ∧
    (∀ i j : Coord, Complex.normSq (inner ℂ (B3 i) (B4 j)) = (1 : ℝ) / 6)

theorem hasFourMUBExtension_of_matrixFamily {H : CMatrix} {B : Fin 4 → CMatrix}
    (hFam : MatrixMUBFamily B) (h0 : B 0 = 1) (h1 : B 1 = scale H) :
    HasFourMUBExtension H := by
  refine ⟨colVec (B 2), colVec (B 3),
    colVec_orthonormal (hFam.1 2), colVec_orthonormal (hFam.1 3), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [stdBasis_apply, ← h0, inner_colVec]; exact hFam.2 0 2 (by decide) i j
  · intro i j; rw [stdBasis_apply, ← h0, inner_colVec]; exact hFam.2 0 3 (by decide) i j
  · intro i j; rw [← h1, inner_colVec]; exact hFam.2 1 2 (by decide) i j
  · intro i j; rw [← h1, inner_colVec]; exact hFam.2 1 3 (by decide) i j
  · intro i j; rw [inner_colVec]; exact hFam.2 2 3 (by decide) i j

/-! ## Precomputed 1D `CircleArc` & 5D Fixed-Scale `Int` Ray-Cover Verifier -/

/-- A 1D interval `[lo, hi] ⊆ [0, 1]` paired with its integer-scaled complex box `box`
and precomputed column-entry products `prod c k ≈ conj(H[k+1][c]) * box`. -/
structure CircleFrame where
  lo : ℚ
  hi : ℚ
  hle : lo ≤ hi := by decide
  box : Rect
  prod : Fin 6 → Fin 5 → Rect
  deriving Repr, DecidableEq

/-- Binary partition tree over `[0, 1]` storing precomputed `CircleFrame`s. -/
inductive CircleArc
  | tip (frame : CircleFrame)
  | fork (frame : CircleFrame) (left right : CircleArc)
  deriving Repr

def CircleArc.frame : CircleArc → CircleFrame
  | .tip f => f
  | .fork f _ _ => f

def CircleFrame.toRatInterval (f : CircleFrame) : RatInterval :=
  ⟨f.lo, f.hi, f.hle⟩

/-- Check that `r` encloses `B` at integer scale `S`. -/
def rectEnclosesBox (S : ℕ+) (r : Rect) (B : ComplexRatBox) : Bool :=
  decide ((r.re.lo : ℚ) ≤ (S : ℚ) * B.re.lo &&
          (S : ℚ) * B.re.hi ≤ (r.re.hi : ℚ) &&
          (r.im.lo : ℚ) ≤ (S : ℚ) * B.im.lo &&
          (S : ℚ) * B.im.hi ≤ (r.im.hi : ℚ))

theorem rectEnclosesBox_sound {S : ℕ+} {r : Rect} {B : ComplexRatBox} {z : ℂ}
    (hc : rectEnclosesBox S r B = true) (hz : B.mem z) : r.has S z := by
  simp only [rectEnclosesBox, decide_eq_true_eq, Bool.and_eq_true] at hc
  exact Rect.has_of_complexRatBox hz hc.1.1.1 hc.1.1.2 hc.1.2 hc.2

def rectSubset (a b : Rect) : Bool :=
  decide (b.re.lo ≤ a.re.lo && a.re.hi ≤ b.re.hi &&
          b.im.lo ≤ a.im.lo && a.im.hi ≤ b.im.hi)

theorem rectSubset_sound {S : ℕ+} {a b : Rect} {z : ℂ}
    (hs : rectSubset a b = true) (ha : a.has S z) : b.has S z := by
  simp only [rectSubset, decide_eq_true_eq, Bool.and_eq_true] at hs
  refine ⟨⟨le_trans (by exact_mod_cast hs.1.1.1) ha.1.1,
           le_trans ha.1.2 (by exact_mod_cast hs.1.1.2)⟩,
          ⟨le_trans (by exact_mod_cast hs.1.2) ha.2.1,
           le_trans ha.2.2 (by exact_mod_cast hs.2)⟩⟩

def CircleFrame.prodGood (Hconj : Fin 6 → Coord → Rect) (f : CircleFrame) : Bool :=
  (List.finRange 6).all fun c =>
    (List.finRange 5).all fun k =>
      decide (f.prod c k = (Hconj c k.succ).times f.box)

theorem CircleFrame.prodGood_eq {Hconj : Fin 6 → Coord → Rect} {f : CircleFrame}
    (hg : f.prodGood Hconj = true) (c : Fin 6) (k : Fin 5) :
    f.prod c k = (Hconj c k.succ).times f.box := by
  simp only [prodGood, List.all_eq_true, List.mem_finRange, decide_eq_true_eq] at hg
  exact hg c trivial k trivial

/-- Check that a `CircleArc` validly covers `[lo, hi]` with sound trig boxes and products.
At `tip`, verifies `box` against `exp2PiIBox`; at `fork`, checks exact phase splitting and
`rectSubset` containment (zero trig re-evaluation at internal nodes). -/
def CircleArc.good (S : ℕ+) (Hconj : Fin 6 → Coord → Rect) : CircleArc → Bool
  | .tip f =>
    f.prodGood Hconj && rectEnclosesBox S f.box (exp2PiIBox f.toRatInterval)
  | .fork f l r =>
    let lf := l.frame
    let rf := r.frame
    f.prodGood Hconj &&
    decide (f.lo = lf.lo && lf.hi = rf.lo && rf.hi = f.hi) &&
    rectSubset lf.box f.box && rectSubset rf.box f.box &&
    l.good S Hconj && r.good S Hconj

theorem CircleArc.good_frame_has {S : ℕ+} {Hconj : Fin 6 → Coord → Rect} :
    ∀ {a : CircleArc}, a.good S Hconj = true →
      ∀ {θ : ℝ}, a.frame.toRatInterval.mem θ →
        a.frame.box.has S (Complex.exp (2 * Real.pi * θ * Complex.I)) ∧
        a.frame.prodGood Hconj = true
  | .tip f, hg, θ, hθ => by
    simp only [CircleArc.good, Bool.and_eq_true] at hg
    exact ⟨rectEnclosesBox_sound hg.2 (exp2PiIBox_mem f.toRatInterval hθ), hg.1⟩
  | .fork f l r, hg, θ, hθ => by
    simp only [CircleArc.good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨hprod, hsplit⟩, hsubL⟩, hsubR⟩, hgL⟩, hgR⟩ := hg
    have hsplit1 : f.lo = l.frame.lo := hsplit.1.1
    have hsplit2 : l.frame.hi = r.frame.lo := hsplit.1.2
    have hsplit3 : r.frame.hi = f.hi := hsplit.2
    refine ⟨?_, hprod⟩
    dsimp [CircleArc.frame, CircleFrame.toRatInterval, RatInterval.mem] at hθ
    cases le_total θ (l.frame.hi : ℝ) with
    | inl hle =>
      have hθL : l.frame.toRatInterval.mem θ := by
        refine ⟨?_, hle⟩
        simpa [CircleFrame.toRatInterval, hsplit1] using hθ.1
      exact rectSubset_sound hsubL (CircleArc.good_frame_has hgL hθL).1
    | inr hge =>
      have hθR : r.frame.toRatInterval.mem θ := by
        refine ⟨?_, ?_⟩
        · simpa [CircleFrame.toRatInterval, hsplit2] using hge
        · simpa [CircleFrame.toRatInterval, hsplit3] using hθ.2
      exact rectSubset_sound hsubR (CircleArc.good_frame_has hgR hθR).1

/-- 5D phase coordinate slot (`0..4` corresponding to `φ_0 .. φ_4`). -/
inductive RaySlot | a | b | c | d | e
  deriving DecidableEq, Repr

def RaySlot.toFin : RaySlot → Fin 5
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4

/-- Preorder 5D ray-cover plan tree. -/
inductive RayPlan
  | colHit (col : Fin 6)
  | labelHit (lbl : Nat)
  | split (slot : RaySlot) (left right : RayPlan)
  deriving Repr

/-- Integer-scaled column dot-product enclosure `(H^* v)_c` at scale `S * S`. -/
def rayColImageBox (S : ℕ+) (Hconj : Fin 6 → Coord → Rect) (c : Fin 6) (v : Fin 5 → CircleArc) :
    Rect :=
  let term0 := (Hconj c 0).times ⟨⟨(S : ℤ), (S : ℤ)⟩, ⟨0, 0⟩⟩
  let t1 := (v 0).frame.prod c 0
  let t2 := (v 1).frame.prod c 1
  let t3 := (v 2).frame.prod c 2
  let t4 := (v 3).frame.prod c 3
  let t5 := (v 4).frame.prod c 4
  ((((term0.plus t1).plus t2).plus t3).plus t4).plus t5

def checkLabelContains (lbl : RatBox 5) (v : Fin 5 → CircleArc) : Bool :=
  (List.finRange 5).all fun k =>
    let f := (v k).frame
    decide ((lbl k).lo ≤ f.lo && f.hi ≤ (lbl k).hi)

def checkRayPlan (S : ℕ+) (Hconj : Fin 6 → Coord → Rect) (labels : Array (RatBox 5)) :
    RayPlan → (Fin 5 → CircleArc) → Bool
  | .colHit c, v =>
    let sixS4 : ℤ := 6 * (S : ℤ) ^ 4
    (rayColImageBox S Hconj c v).normSq.misses sixS4 sixS4
  | .labelHit idx, v =>
    if h : idx < labels.size then
      checkLabelContains labels[idx] v
    else
      false
  | .split s l r, v =>
    match v s.toFin with
    | .tip _ => false
    | .fork _ leftArc rightArc =>
      checkRayPlan S Hconj labels l (Function.update v s.toFin leftArc) &&
      checkRayPlan S Hconj labels r (Function.update v s.toFin rightArc)

/-- Sharded composable 5D ray-cover proof witness. -/
inductive CertifiedRay (S : ℕ+) (Hconj : Fin 6 → Coord → Rect)
    (labels : Array (RatBox 5)) : (Fin 5 → CircleArc) → Prop
  | checked {v} (p : RayPlan)
      (h : checkRayPlan S Hconj labels p v = true) :
      CertifiedRay S Hconj labels v
  | split {v} (s : RaySlot) {f l r}
      (h : v s.toFin = .fork f l r)
      (left : CertifiedRay S Hconj labels (Function.update v s.toFin l))
      (right : CertifiedRay S Hconj labels (Function.update v s.toFin r)) :
      CertifiedRay S Hconj labels v

def ArcRegionGood (S : ℕ+) (Hconj : Fin 6 → Coord → Rect) (v : Fin 5 → CircleArc)
    (φ : Fin 5 → ℝ) : Prop :=
  ∀ k : Fin 5, (v k).good S Hconj = true ∧ (v k).frame.toRatInterval.mem (φ k)

private lemma arcRegion_update {S : ℕ+} {Hconj : Fin 6 → Coord → Rect}
    {v : Fin 5 → CircleArc} {φ : Fin 5 → ℝ} (hv : ArcRegionGood S Hconj v φ)
    (s : Fin 5) {a : CircleArc} (ha : a.good S Hconj = true ∧ a.frame.toRatInterval.mem (φ s)) :
    ArcRegionGood S Hconj (Function.update v s a) φ := by
  intro k
  by_cases hk : k = s
  · subst hk; simpa [Function.update] using ha
  · simpa [Function.update, hk] using hv k

private lemma split_arcRegion {S : ℕ+} {Hconj : Fin 6 → Coord → Rect}
    {v : Fin 5 → CircleArc} {φ : Fin 5 → ℝ} {s : Fin 5} {f : CircleFrame} {l r : CircleArc}
    (heq : v s = .fork f l r) (hv : ArcRegionGood S Hconj v φ) :
    ArcRegionGood S Hconj (Function.update v s l) φ ∨
    ArcRegionGood S Hconj (Function.update v s r) φ := by
  obtain ⟨hg, hmem⟩ := hv s
  rw [heq] at hg hmem
  simp only [CircleArc.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨_, hsplit⟩, _⟩, _⟩, hgL⟩, hgR⟩ := hg
  dsimp [CircleArc.frame, CircleFrame.toRatInterval, RatInterval.mem] at hmem
  cases le_total (φ s) (l.frame.hi : ℝ) with
  | inl hle =>
    refine .inl (arcRegion_update hv s ⟨hgL, ?_, hle⟩)
    simpa [CircleFrame.toRatInterval, hsplit.1.1] using hmem.1
  | inr hge =>
    refine .inr (arcRegion_update hv s ⟨hgR, ?_, ?_⟩)
    · simpa [CircleFrame.toRatInterval, hsplit.1.2] using hge
    · simpa [CircleFrame.toRatInterval, hsplit.2] using hmem.2

def HconjCorrect (S : ℕ+) (Hconj : Fin 6 → Coord → Rect) (H : CMatrix) : Prop :=
  ∀ (c : Fin 6) (r : Coord), (Hconj c r).has S (star (H r c))

theorem rayColImageBox_has {S : ℕ+} {Hconj : Fin 6 → Coord → Rect} {H : CMatrix}
    (hH : HconjCorrect S Hconj H) {v : Fin 5 → CircleArc} {φ : Fin 5 → ℝ}
    (hv : ArcRegionGood S Hconj v φ) (c : Fin 6) :
    (rayColImageBox S Hconj c v).has (S * S)
      (star (H 0 c) * 1 +
        (star (H 1 c) * Complex.exp (2 * Real.pi * φ 0 * Complex.I) +
         star (H 2 c) * Complex.exp (2 * Real.pi * φ 1 * Complex.I) +
         star (H 3 c) * Complex.exp (2 * Real.pi * φ 2 * Complex.I) +
         star (H 4 c) * Complex.exp (2 * Real.pi * φ 3 * Complex.I) +
         star (H 5 c) * Complex.exp (2 * Real.pi * φ 4 * Complex.I))) := by
  have hfixed : (⟨⟨(S : ℤ), (S : ℤ)⟩, ⟨0, 0⟩⟩ : Rect).has S (1 : ℂ) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp
  have h0 : ((Hconj c 0).times ⟨⟨(S : ℤ), (S : ℤ)⟩, ⟨0, 0⟩⟩).has (S * S) (star (H 0 c) * 1) :=
    Rect.times_has (hH c 0) hfixed
  have hterm (k : Fin 5) :
      ((v k).frame.prod c k).has (S * S)
        (star (H k.succ c) * Complex.exp (2 * Real.pi * φ k * Complex.I)) := by
    obtain ⟨hgood, hmem⟩ := hv k
    obtain ⟨hbox, hprod⟩ := CircleArc.good_frame_has hgood hmem
    rw [CircleFrame.prodGood_eq hprod c k]
    exact Rect.times_has (hH c k.succ) hbox
  have h01 : (0 : Fin 5).succ = 1 := rfl
  have h12 : (1 : Fin 5).succ = 2 := rfl
  have h23 : (2 : Fin 5).succ = 3 := rfl
  have h34 : (3 : Fin 5).succ = 4 := rfl
  have h45 : (4 : Fin 5).succ = 5 := rfl
  have t1 := hterm 0; rw [h01] at t1
  have t2 := hterm 1; rw [h12] at t2
  have t3 := hterm 2; rw [h23] at t3
  have t4 := hterm 3; rw [h34] at t4
  have t5 := hterm 4; rw [h45] at t5
  simpa only [rayColImageBox, add_assoc] using
    Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has h0 t1)
      t2) t3) t4) t5

/-- Any `φ ∈ [0, 1]^5` whose `ArcRegionGood` tree is `CertifiedRay` is either excluded from
being unbiased to `H` or lies inside one of the `labels`. -/
theorem certifiedRay_sound {S : ℕ+} {Hconj : Fin 6 → Coord → Rect}
    {labels : Array (RatBox 5)} {H : CMatrix} (hH : HconjCorrect S Hconj H)
    {v : Fin 5 → CircleArc} (hc : CertifiedRay S Hconj labels v) {φ : Fin 5 → ℝ}
    (hv : ArcRegionGood S Hconj v φ) :
    (∃ c : Coord,
      Complex.normSq (∑ r : Coord, star (H r c) *
        (if hr : r = 0 then (1 : ℂ)
         else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I))) ≠ 6) ∨
    (∃ idx : ℕ, ∃ hidx : idx < labels.size, (labels[idx]).mem φ) := by
  have check_sound : ∀ (p : RayPlan) {v' : Fin 5 → CircleArc},
      checkRayPlan S Hconj labels p v' = true → ArcRegionGood S Hconj v' φ →
      (∃ c : Coord,
        Complex.normSq (∑ r : Coord, star (H r c) *
          (if hr : r = 0 then (1 : ℂ)
           else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I))) ≠ 6) ∨
      (∃ idx : ℕ, ∃ hidx : idx < labels.size, (labels[idx]).mem φ) := by
    intro p
    induction p with
    | colHit c =>
      intro v' hp hv'
      left
      refine ⟨c, ?_⟩
      simp only [checkRayPlan] at hp
      have him := rayColImageBox_has hH hv' c
      have hnsq := Rect.normSq_has him
      have hmiss := Span.misses_point_sound hp hnsq
      have hsum : (∑ r : Coord, star (H r c) *
          (if hr : r = 0 then (1 : ℂ)
           else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I))) =
          star (H 0 c) * 1 +
            (star (H 1 c) * Complex.exp (2 * Real.pi * φ 0 * Complex.I) +
             star (H 2 c) * Complex.exp (2 * Real.pi * φ 1 * Complex.I) +
             star (H 3 c) * Complex.exp (2 * Real.pi * φ 2 * Complex.I) +
             star (H 4 c) * Complex.exp (2 * Real.pi * φ 3 * Complex.I) +
             star (H 5 c) * Complex.exp (2 * Real.pi * φ 4 * Complex.I)) := by
        simp [Fin.sum_univ_succ, add_assoc]
      rw [hsum]
      intro hEq6
      apply hmiss
      rw [hEq6]
      push_cast
      ring
    | labelHit idx =>
      intro v' hp hv'
      right
      simp only [checkRayPlan] at hp
      split_ifs at hp with hidx
      refine ⟨idx, hidx, fun k => ?_⟩
      simp only [checkLabelContains, List.all_eq_true, List.mem_finRange,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      have hk := hp k trivial
      have hmem := (hv' k).2
      exact ⟨le_trans (by exact_mod_cast hk.1) hmem.1,
             le_trans hmem.2 (by exact_mod_cast hk.2)⟩
    | split s l r ihl ihr =>
      intro v' hp hv'
      simp only [checkRayPlan] at hp
      cases heq : v' s.toFin with
      | tip => simp [heq] at hp
      | fork f la ra =>
        simp only [heq, Bool.and_eq_true] at hp
        cases split_arcRegion heq hv' with
        | inl hL => exact ihl hp.1 hL
        | inr hR => exact ihr hp.2 hR
  induction hc with
  | checked p hp => exact check_sound p hp hv
  | split s heq _ _ ihl ihr =>
    cases split_arcRegion heq hv with
    | inl hL => exact ihl hL
    | inr hR => exact ihr hR

/-! ## Computable Bipartite 6-Clique Exclusion on `labels` -/

/-- Dot product of two integer-scaled `Fin 6 → Rect` vectors at scale `S * S`. -/
def dotRect (u v : Fin 6 → Rect) : Rect :=
  let t0 := (u 0).conjugate.times (v 0)
  let t1 := (u 1).conjugate.times (v 1)
  let t2 := (u 2).conjugate.times (v 2)
  let t3 := (u 3).conjugate.times (v 3)
  let t4 := (u 4).conjugate.times (v 4)
  let t5 := (u 5).conjugate.times (v 5)
  ((((t0.plus t1).plus t2).plus t3).plus t4).plus t5

theorem dotRect_has {S : ℕ+} {u v : Fin 6 → Rect} {x y : Fin 6 → ℂ}
    (hx : ∀ r : Coord, (u r).has S (x r)) (hy : ∀ r : Coord, (v r).has S (y r)) :
    (dotRect u v).has (S * S) (∑ r : Coord, star (x r) * y r) := by
  have ht (r : Coord) : ((u r).conjugate.times (v r)).has (S * S) (star (x r) * y r) :=
    Rect.times_has (Rect.conjugate_has (hx r)) (hy r)
  have hsum : (∑ r : Coord, star (x r) * y r) =
      ((((star (x 0) * y 0 + star (x 1) * y 1) + star (x 2) * y 2) +
        star (x 3) * y 3) + star (x 4) * y 4) + star (x 5) * y 5 := by
    rw [Fin.sum_univ_six]
  rw [hsum]
  exact Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has
    (ht 0) (ht 1)) (ht 2)) (ht 3)) (ht 4)) (ht 5)

/-- Check that `labelRects` has the same size as `labels` and each `labelRects[i]` encloses
`exp(2πi [0, φ_0, ..., φ_4])` at scale `S`. -/
def checkLabelRects (S : ℕ+) (labels : Array (RatBox 5)) (labelRects : Array (Fin 6 → Rect)) :
    Bool :=
  labels.size == labelRects.size &&
  (List.range labels.size).all fun i =>
    if hi : i < labels.size then
      if hir : i < labelRects.size then
        let r0 := labelRects[i] 0
        decide (r0.re.lo ≤ (S : ℤ) && (S : ℤ) ≤ r0.re.hi &&
                r0.im.lo ≤ 0 && 0 ≤ r0.im.hi) &&
        (List.finRange 5).all fun k =>
          rectEnclosesBox S (labelRects[i] k.succ) (exp2PiIBox (labels[i] k))
      else false
    else false

theorem checkLabelRects_sound {S : ℕ+} {labels : Array (RatBox 5)}
    {labelRects : Array (Fin 6 → Rect)}
    (hc : checkLabelRects S labels labelRects = true)
    {i : ℕ} (hi : i < labels.size) {φ : Fin 5 → ℝ} (hφ : (labels[i]).mem φ) :
    ∃ hir : i < labelRects.size,
      ∀ r : Coord, (labelRects[i] r).has S
        (if hr : r = 0 then (1 : ℂ)
         else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I)) := by
  simp only [checkLabelRects, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hc
  have hir : i < labelRects.size := hc.1 ▸ hi
  refine ⟨hir, fun r => ?_⟩
  have hitem := hc.2 i hi
  simp only [hi, hir, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hitem
  have hall := List.all_eq_true.mp hitem.2
  cases r using Fin.cases with
  | zero =>
    simp only [↓reduceDIte]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Complex.one_re, mul_one]; exact_mod_cast hitem.1.1.1.1
    · simp only [Complex.one_re, mul_one]; exact_mod_cast hitem.1.1.1.2
    · simp only [Complex.one_im, mul_zero]; exact_mod_cast hitem.1.1.2
    · simp only [Complex.one_im, mul_zero]; exact_mod_cast hitem.1.2
  | succ k =>
    have hne : k.succ ≠ (0 : Coord) := Fin.succ_ne_zero k
    simp only [hne, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]
    exact rectEnclosesBox_sound (hall k (List.mem_finRange k)) (exp2PiIBox_mem _ (hφ k))

/-- Self-exclusion: no label `i` can contain two orthogonal (`0`) or two unbiased (`6`) vectors. -/
def checkLabelSelfExclusion (S : ℕ+) (labelRects : Array (Fin 6 → Rect)) : Bool :=
  let sixS4 : ℤ := 6 * (S : ℤ) ^ 4
  (List.range labelRects.size).all fun i =>
    if hi : i < labelRects.size then
      let nsq := (dotRect labelRects[i] labelRects[i]).normSq
      nsq.misses 0 0 && nsq.misses sixS4 sixS4
    else false

/-- Edge completeness: `orthoAdj` and `unbAdj` (bitmasks over `0..m-1`) capture every pair `(i, j)`
with `i ≠ j` whose interval overlap squared-norm cannot exclude `0` (resp. `6`). -/
def checkEdgeCompleteness (S : ℕ+) (labelRects : Array (Fin 6 → Rect))
    (orthoAdj unbAdj : Array Nat) : Bool :=
  let m := labelRects.size
  let sixS4 : ℤ := 6 * (S : ℤ) ^ 4
  orthoAdj.size == m && unbAdj.size == m &&
  (List.range m).all fun i =>
    (List.range' (i + 1) (m - (i + 1))).all fun j =>
      if hi : i < m then
        if hj : j < m then
          let nsq := (dotRect labelRects[i] labelRects[j]).normSq
          (nsq.misses 0 0 ||
            (orthoAdj[i]!.testBit j && orthoAdj[j]!.testBit i)) &&
          (nsq.misses sixS4 sixS4 ||
            (unbAdj[i]!.testBit j && unbAdj[j]!.testBit i))
        else false
      else false

/-- Recursive clique detector over bitmask `cands` and `adj` in `[start, m)`. -/
def hasClique (d m : Nat) (adj : Array Nat) (start cands : Nat) : Bool :=
  match d with
  | 0 => true
  | d' + 1 =>
    (List.range' start (m - start)).any fun u =>
      cands.testBit u && hasClique d' m adj (u + 1) (cands &&& adj[u]!)

/-- Recursive bipartite `(6, 6)`-clique detector: finds `6`-clique in `orthoAdj` whose
common `unbAdj`-neighborhood contains a `6`-clique in `orthoAdj`. -/
def hasBipartite6Clique (d m : Nat) (orthoAdj unbAdj : Array Nat)
    (start cands ubCommon : Nat) : Bool :=
  if ubCommon == 0 then
    false
  else
    match d with
    | 0 => hasClique 6 m orthoAdj 0 ubCommon
    | d' + 1 =>
      (List.range' start (m - start)).any fun u =>
        cands.testBit u &&
        hasBipartite6Clique d' m orthoAdj unbAdj (u + 1)
          (cands &&& orthoAdj[u]!) (ubCommon &&& unbAdj[u]!)

def checkNoBipartite6Clique (m : Nat) (orthoAdj unbAdj : Array Nat) : Bool :=
  let allMask := (1 <<< m) - 1
  !hasBipartite6Clique 6 m orthoAdj unbAdj 0 allMask allMask

private lemma testBit_allMask {m u : Nat} (hu : u < m) :
    (((1 <<< m) - 1 : Nat).testBit u) = true := by
  have h1 : (1 <<< m) - 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hu

private lemma hasClique_sound :
    ∀ (d m : Nat) (adj : Array Nat) (start cands : Nat)
      (f : Fin d → Nat)
      (_hinc : ∀ i j : Fin d, i < j → f i < f j)
      (_hbound : ∀ i : Fin d, start ≤ f i ∧ f i < m)
      (_hcands : ∀ i : Fin d, cands.testBit (f i) = true)
      (_hadj : ∀ i j : Fin d, i < j → (adj[(f i)]!).testBit (f j) = true),
      hasClique d m adj start cands = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | d + 1, m, adj, start, cands, f, hinc, hbound, hcands, hadj => by
    simp only [hasClique, List.any_eq_true, List.mem_range']
    refine ⟨f 0, ⟨f 0 - start, by have := (hbound 0).1; have := (hbound 0).2; omega,
      by have := (hbound 0).1; omega⟩, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨hcands 0, hasClique_sound d m adj (f 0 + 1) (cands &&& adj[f 0]!)
      (fun i => f i.succ) ?_ ?_ ?_ ?_⟩
    · intro i j hij; exact hinc i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    · intro i
      exact ⟨Nat.succ_le_of_lt (hinc 0 i.succ (Fin.succ_pos i)), (hbound i.succ).2⟩
    · intro i
      rw [Nat.testBit_and, hcands i.succ, hadj 0 i.succ (Fin.succ_pos i)]
      rfl
    · intro i j hij
      exact hadj i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private lemma nat_ne_zero_of_testBit {x u : Nat} (h : x.testBit u = true) : x ≠ 0 := by
  intro hx
  subst hx
  simp at h

private lemma hasBipartite6Clique_sound :
    ∀ (d m : Nat) (orthoAdj unbAdj : Array Nat) (start cands ubCommon : Nat)
      (f : Fin d → Nat) (g : Fin 6 → Nat)
      (_hf_inc : ∀ i j : Fin d, i < j → f i < f j)
      (_hf_bnd : ∀ i : Fin d, start ≤ f i ∧ f i < m)
      (_hf_cands : ∀ i : Fin d, cands.testBit (f i) = true)
      (_hf_ortho : ∀ i j : Fin d, i < j → (orthoAdj[(f i)]!).testBit (f j) = true)
      (_hg_inc : ∀ i j : Fin 6, i < j → g i < g j)
      (_hg_bnd : ∀ i : Fin 6, g i < m)
      (_hg_ub : ∀ i : Fin 6, ubCommon.testBit (g i) = true)
      (_hg_ortho : ∀ i j : Fin 6, i < j → (orthoAdj[(g i)]!).testBit (g j) = true)
      (_hfg_unb : ∀ (i : Fin d) (j : Fin 6), (unbAdj[(f i)]!).testBit (g j) = true),
      hasBipartite6Clique d m orthoAdj unbAdj start cands ubCommon = true
  | 0, m, orthoAdj, unbAdj, start, cands, ubCommon, f, g,
      _hf_inc, _hf_bnd, _hf_cands, _hf_ortho, hg_inc, hg_bnd, hg_ub, hg_ortho, _hfg_unb => by
    have hub_ne : ubCommon ≠ 0 := nat_ne_zero_of_testBit (hg_ub 0)
    simp only [hasBipartite6Clique, beq_iff_eq, hub_ne, ↓reduceIte]
    exact hasClique_sound 6 m orthoAdj 0 ubCommon g hg_inc
      (fun i => ⟨Nat.zero_le _, hg_bnd i⟩) hg_ub hg_ortho
  | d + 1, m, orthoAdj, unbAdj, start, cands, ubCommon, f, g,
      hf_inc, hf_bnd, hf_cands, hf_ortho, hg_inc, hg_bnd, hg_ub, hg_ortho, hfg_unb => by
    have hub_ne : ubCommon ≠ 0 := nat_ne_zero_of_testBit (hg_ub 0)
    simp only [hasBipartite6Clique, beq_iff_eq, hub_ne, ↓reduceIte,
      List.any_eq_true, List.mem_range']
    refine ⟨f 0, ⟨f 0 - start, by have := (hf_bnd 0).1; have := (hf_bnd 0).2; omega,
      by have := (hf_bnd 0).1; omega⟩, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨hf_cands 0,
      hasBipartite6Clique_sound d m orthoAdj unbAdj (f 0 + 1)
        (cands &&& orthoAdj[f 0]!) (ubCommon &&& unbAdj[f 0]!)
        (fun i => f i.succ) g ?_ ?_ ?_ ?_ hg_inc hg_bnd ?_ hg_ortho ?_⟩
    · intro i j hij; exact hf_inc i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    · intro i
      exact ⟨Nat.succ_le_of_lt (hf_inc 0 i.succ (Fin.succ_pos i)), (hf_bnd i.succ).2⟩
    · intro i
      rw [Nat.testBit_and, hf_cands i.succ, hf_ortho 0 i.succ (Fin.succ_pos i)]
      rfl
    · intro i j hij
      exact hf_ortho i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    · intro j
      rw [Nat.testBit_and, hg_ub j, hfg_unb 0 j]
      rfl
    · intro i j
      exact hfg_unb i.succ j

/-- Combined computable bipartite 6-clique exclusion predicate on `labels`. -/
def checkBipartite6Clique (S : ℕ+) (labels : Array (RatBox 5))
    (labelRects : Array (Fin 6 → Rect)) (orthoAdj unbAdj : Array Nat) : Bool :=
  checkLabelRects S labels labelRects &&
  checkLabelSelfExclusion S labelRects &&
  checkEdgeCompleteness S labelRects orthoAdj unbAdj &&
  checkNoBipartite6Clique labels.size orthoAdj unbAdj

/-! ## Combined Quartet-Exclusion Soundness Theorem -/

/-- If `checkBipartite6Clique = true` and `CertifiedRay` covers `[0, 1]^5` for an integer-scaled
conjugate matrix `Hconj` enclosing `H`, then `H` admits NO 4-MUB extension (`¬ HasFourMUBExtension H`). -/
theorem quartetExclusion_sound {S : ℕ+} {Hconj : Fin 6 → Coord → Rect}
    {labels : Array (RatBox 5)} {labelRects : Array (Fin 6 → Rect)}
    {orthoAdj unbAdj : Array Nat} {rootArcs : Fin 5 → CircleArc}
    {H : CMatrix}
    (hH : HconjCorrect S Hconj H)
    (hroot : ∀ k : Fin 5, (rootArcs k).good S Hconj = true ∧
      (rootArcs k).frame.lo ≤ 0 ∧ 1 ≤ (rootArcs k).frame.hi)
    (hray : CertifiedRay S Hconj labels rootArcs)
    (hclique : checkBipartite6Clique S labels labelRects orthoAdj unbAdj = true) :
    ¬ HasFourMUBExtension H := by
  rintro ⟨B3, B4, hB3o, hB4o, hB3std, hB4std, hB3H, hB4H, hB34⟩
  simp only [checkBipartite6Clique, Bool.and_eq_true] at hclique
  obtain ⟨⟨⟨hRects, hSelf⟩, hEdges⟩, hNoClique⟩ := hclique
  -- Step 1: Dephase every vector in B3 and B4 into `[0, 1]^5`, then assign a label index `< m`.
  have extract_label (w : Space)
      (hw_std : ∀ c : Coord, Complex.normSq (inner ℂ (stdBasis c) w) = (1 : ℝ) / 6)
      (hw_H : ∀ c : Coord, Complex.normSq (inner ℂ (colVec (scale H) c) w) = (1 : ℝ) / 6) :
      ∃ (u : ℂ) (v : Coord → ℂ) (idx : ℕ) (hidx : idx < labels.size) (hir : idx < labelRects.size),
        Complex.normSq u = 1 ∧
        w = (u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v ∧
        (∀ r : Coord, (labelRects[idx] r).has S (v r)) := by
    obtain ⟨u, v, hu, hv_deph, hw_eq⟩ := dephased_flat_of_unbiased_std w hw_std
    obtain ⟨φ, hφ01, hv0, hv_exp⟩ := exists_phases_of_dephased_flat hv_deph
    have hArcReg : ArcRegionGood S Hconj rootArcs φ := fun k =>
      ⟨(hroot k).1,
       le_trans (by exact_mod_cast (hroot k).2.1) (hφ01 k).1,
       le_trans (hφ01 k).2 (by exact_mod_cast (hroot k).2.2)⟩
    have hv_eq (r : Coord) :
        v r = (if hr : r = 0 then (1 : ℂ)
               else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I)) := by
      cases r using Fin.cases with
      | zero => exact hv0
      | succ k =>
        have hne : k.succ ≠ (0 : Coord) := Fin.succ_ne_zero k
        simp only [hne, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]
        exact hv_exp k
    cases certifiedRay_sound hH hray hArcReg with
    | inl hCol =>
      exfalso
      obtain ⟨c, hne⟩ := hCol
      have hov := hw_H c
      rw [hw_eq, overlap_col_unnorm_of_dephased H c hu v] at hov
      have hsum_eq : (∑ r : Coord, star (H r c) * v r) =
          (∑ r : Coord, star (H r c) *
            (if hr : r = 0 then (1 : ℂ)
             else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hv_eq r]
      rw [hsum_eq] at hov
      apply hne
      linarith
    | inr hLbl =>
      obtain ⟨idx, hidx, hφ_mem⟩ := hLbl
      obtain ⟨hir, hrect⟩ := checkLabelRects_sound hRects hidx hφ_mem
      refine ⟨u, v, idx, hidx, hir, hu, hw_eq, fun r => ?_⟩
      rw [hv_eq r]
      exact hrect r
  have h3_ex (j : Coord) :
      ∃ (u : ℂ) (v : Coord → ℂ) (idx : ℕ) (hidx : idx < labels.size) (hir : idx < labelRects.size),
        Complex.normSq u = 1 ∧
        B3 j = (u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v ∧
        (∀ r : Coord, (labelRects[idx] r).has S (v r)) :=
    extract_label (B3 j) (fun c => hB3std c j) (fun c => hB3H c j)
  have h4_ex (j : Coord) :
      ∃ (u : ℂ) (v : Coord → ℂ) (idx : ℕ) (hidx : idx < labels.size) (hir : idx < labelRects.size),
        Complex.normSq u = 1 ∧
        B4 j = (u * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) • WithLp.toLp 2 v ∧
        (∀ r : Coord, (labelRects[idx] r).has S (v r)) :=
    extract_label (B4 j) (fun c => hB4std c j) (fun c => hB4H c j)
  choose u3 v3 idx3 hidx3 hir3 hu3 hB3eq hrect3 using h3_ex
  choose u4 v4 idx4 hidx4 hir4 hu4 hB4eq hrect4 using h4_ex
  -- Step 2: Distinctness & adjacency via self-exclusion and edge-completeness.
  have h_size_eq : labels.size = labelRects.size := by
    simp only [checkLabelRects, Bool.and_eq_true, beq_iff_eq] at hRects
    exact hRects.1
  have self_no_ortho {i : ℕ} (hi : i < labelRects.size) {x y : Coord → ℂ}
      (hx : ∀ r, (labelRects[i] r).has S (x r)) (hy : ∀ r, (labelRects[i] r).has S (y r)) :
      Complex.normSq (∑ r : Coord, star (x r) * y r) ≠ 0 := by
    simp only [checkLabelSelfExclusion, List.all_eq_true, List.mem_range] at hSelf
    have hs := hSelf i hi
    simp only [hi, ↓reduceDIte, Bool.and_eq_true] at hs
    have hnsq := Rect.normSq_has (dotRect_has hx hy)
    have hmiss := Span.misses_point_sound hs.1 hnsq
    intro h0
    apply hmiss
    rw [h0]
    simp
  have self_no_unb {i : ℕ} (hi : i < labelRects.size) {x y : Coord → ℂ}
      (hx : ∀ r, (labelRects[i] r).has S (x r)) (hy : ∀ r, (labelRects[i] r).has S (y r)) :
      Complex.normSq (∑ r : Coord, star (x r) * y r) ≠ 6 := by
    simp only [checkLabelSelfExclusion, List.all_eq_true, List.mem_range] at hSelf
    have hs := hSelf i hi
    simp only [hi, ↓reduceDIte, Bool.and_eq_true] at hs
    have hnsq := Rect.normSq_has (dotRect_has hx hy)
    have hmiss := Span.misses_point_sound hs.2 hnsq
    intro h6
    apply hmiss
    rw [h6]
    push_cast
    ring
  have edge_ortho {i j : ℕ} (hi : i < labelRects.size) (hj : j < labelRects.size) (hij : i ≠ j)
      {x y : Coord → ℂ} (hx : ∀ r, (labelRects[i] r).has S (x r))
      (hy : ∀ r, (labelRects[j] r).has S (y r))
      (h0 : Complex.normSq (∑ r : Coord, star (x r) * y r) = 0) :
      (orthoAdj[i]!).testBit j = true := by
    simp only [checkEdgeCompleteness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, List.mem_range'] at hEdges
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hpair := hEdges.2 i hi j ⟨j - (i + 1), by omega, by omega⟩
      simp only [hi, hj, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true] at hpair
      rcases hpair.1 with hmiss | hadj
      · exfalso
        have hnsq := Rect.normSq_has (dotRect_has hx hy)
        have hnp := Span.misses_point_sound hmiss hnsq
        apply hnp; rw [h0]; simp
      · exact hadj.1
    · exact absurd heq hij
    · have hpair := hEdges.2 j hj i ⟨i - (j + 1), by omega, by omega⟩
      simp only [hj, hi, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true] at hpair
      rcases hpair.1 with hmiss | hadj
      · exfalso
        have hnsq := Rect.normSq_has (dotRect_has hy hx)
        have hnp := Span.misses_point_sound hmiss hnsq
        have h0' : Complex.normSq (∑ r : Coord, star (y r) * x r) = 0 := by
          have hconj : (∑ r : Coord, star (y r) * x r) = star (∑ r : Coord, star (x r) * y r) := by
            rw [star_sum]; simp [star_mul, mul_comm]
          have hconj2 : Complex.normSq (star (∑ r : Coord, star (x r) * y r)) =
              Complex.normSq (∑ r : Coord, star (x r) * y r) := by
            simpa [Complex.star_def] using Complex.normSq_conj (∑ r : Coord, star (x r) * y r)
          rw [hconj, hconj2, h0]
        apply hnp; rw [h0']; simp
      · exact hadj.2
  have edge_unb {i j : ℕ} (hi : i < labelRects.size) (hj : j < labelRects.size) (hij : i ≠ j)
      {x y : Coord → ℂ} (hx : ∀ r, (labelRects[i] r).has S (x r))
      (hy : ∀ r, (labelRects[j] r).has S (y r))
      (h6 : Complex.normSq (∑ r : Coord, star (x r) * y r) = 6) :
      (unbAdj[i]!).testBit j = true := by
    simp only [checkEdgeCompleteness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, List.mem_range'] at hEdges
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hpair := hEdges.2 i hi j ⟨j - (i + 1), by omega, by omega⟩
      simp only [hi, hj, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true] at hpair
      rcases hpair.2 with hmiss | hadj
      · exfalso
        have hnsq := Rect.normSq_has (dotRect_has hx hy)
        have hnp := Span.misses_point_sound hmiss hnsq
        apply hnp; rw [h6]; push_cast; ring
      · exact hadj.1
    · exact absurd heq hij
    · have hpair := hEdges.2 j hj i ⟨i - (j + 1), by omega, by omega⟩
      simp only [hj, hi, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true] at hpair
      rcases hpair.2 with hmiss | hadj
      · exfalso
        have hnsq := Rect.normSq_has (dotRect_has hy hx)
        have hnp := Span.misses_point_sound hmiss hnsq
        have h6' : Complex.normSq (∑ r : Coord, star (y r) * x r) = 6 := by
          have hconj : (∑ r : Coord, star (y r) * x r) = star (∑ r : Coord, star (x r) * y r) := by
            rw [star_sum]; simp [star_mul, mul_comm]
          have hconj2 : Complex.normSq (star (∑ r : Coord, star (x r) * y r)) =
              Complex.normSq (∑ r : Coord, star (x r) * y r) := by
            simpa [Complex.star_def] using Complex.normSq_conj (∑ r : Coord, star (x r) * y r)
          rw [hconj, hconj2, h6]
        apply hnp; rw [h6']; push_cast; ring
      · exact hadj.2
  have hsub : ∀ {i j : ℕ} (hi : i < labelRects.size) (hj : j < labelRects.size),
      i = j → labelRects[i] = labelRects[j] := by
    intro i j _ _ hij; subst hij; rfl
  have hB3_inj : Function.Injective idx3 := by
    intro a b hab
    by_contra hne
    have hinner0 : inner ℂ (B3 a) (B3 b) = 0 := by
      have := orthonormal_iff_ite.mp hB3o a b
      simpa [hne] using this
    have hov : Complex.normSq (inner ℂ (B3 a) (B3 b)) = 0 := by simp [hinner0]
    rw [hB3eq a, hB3eq b, overlap_unnorm_of_dephased (hu3 a) (hu3 b)] at hov
    have hsum0 : Complex.normSq (∑ r : Coord, star (v3 a r) * v3 b r) = 0 := by linarith
    have heq := hsub (hir3 a) (hir3 b) hab
    exact self_no_ortho (hir3 a) (hrect3 a) (fun r => by rw [heq]; exact hrect3 b r) hsum0
  have hB4_inj : Function.Injective idx4 := by
    intro a b hab
    by_contra hne
    have hinner0 : inner ℂ (B4 a) (B4 b) = 0 := by
      have := orthonormal_iff_ite.mp hB4o a b
      simpa [hne] using this
    have hov : Complex.normSq (inner ℂ (B4 a) (B4 b)) = 0 := by simp [hinner0]
    rw [hB4eq a, hB4eq b, overlap_unnorm_of_dephased (hu4 a) (hu4 b)] at hov
    have hsum0 : Complex.normSq (∑ r : Coord, star (v4 a r) * v4 b r) = 0 := by linarith
    have heq := hsub (hir4 a) (hir4 b) hab
    exact self_no_ortho (hir4 a) (hrect4 a) (fun r => by rw [heq]; exact hrect4 b r) hsum0
  have h34_disj (a b : Coord) : idx3 a ≠ idx4 b := by
    intro hab
    have hov := hB34 a b
    rw [hB3eq a, hB4eq b, overlap_unnorm_of_dephased (hu3 a) (hu4 b)] at hov
    have hsum6 : Complex.normSq (∑ r : Coord, star (v3 a r) * v4 b r) = 6 := by linarith
    have heq := hsub (hir3 a) (hir4 b) hab
    exact self_no_unb (hir3 a) (hrect3 a) (fun r => by rw [heq]; exact hrect4 b r) hsum6
  -- Step 3: Sort `idx3` and `idx4` strictly ascending via `Finset.orderEmbOfFin` to fire `hasBipartite6Clique_sound`.
  let s3 : Finset ℕ := Finset.univ.image idx3
  have hs3_card : s3.card = 6 := by
    rw [Finset.card_image_of_injective _ hB3_inj, Finset.card_fin]
  let fEmb : Fin 6 ↪o ℕ := s3.orderEmbOfFin hs3_card
  let s4 : Finset ℕ := Finset.univ.image idx4
  have hs4_card : s4.card = 6 := by
    rw [Finset.card_image_of_injective _ hB4_inj, Finset.card_fin]
  let gEmb : Fin 6 ↪o ℕ := s4.orderEmbOfFin hs4_card
  have hf_mem (i : Fin 6) : ∃ a : Coord, idx3 a = fEmb i := by
    have hm : fEmb i ∈ s3 := Finset.orderEmbOfFin_mem s3 hs3_card i
    simpa [s3] using hm
  have hg_mem (j : Fin 6) : ∃ b : Coord, idx4 b = gEmb j := by
    have hm : gEmb j ∈ s4 := Finset.orderEmbOfFin_mem s4 hs4_card j
    simpa [s4] using hm
  choose aOf haOf using hf_mem
  choose bOf hbOf using hg_mem
  have haOf_inj : Function.Injective aOf := by
    intro i j hij
    apply fEmb.injective
    rw [← haOf i, ← haOf j, hij]
  have hbOf_inj : Function.Injective bOf := by
    intro i j hij
    apply gEmb.injective
    rw [← hbOf i, ← hbOf j, hij]
  have hFound : hasBipartite6Clique 6 labels.size orthoAdj unbAdj 0
      ((1 <<< labels.size) - 1) ((1 <<< labels.size) - 1) = true := by
    refine hasBipartite6Clique_sound 6 labels.size orthoAdj unbAdj 0
      ((1 <<< labels.size) - 1) ((1 <<< labels.size) - 1)
      fEmb gEmb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j hij; exact fEmb.strictMono hij
    · intro i; exact ⟨Nat.zero_le _, haOf i ▸ hidx3 (aOf i)⟩
    · intro i; exact testBit_allMask (haOf i ▸ hidx3 (aOf i))
    · intro i j hij
      have hne : aOf i ≠ aOf j := fun h => absurd (haOf_inj h) (ne_of_lt hij)
      have hinner0 : inner ℂ (B3 (aOf i)) (B3 (aOf j)) = 0 := by
        have := orthonormal_iff_ite.mp hB3o (aOf i) (aOf j)
        simpa [hne] using this
      have hov : Complex.normSq (inner ℂ (B3 (aOf i)) (B3 (aOf j))) = 0 := by simp [hinner0]
      rw [hB3eq (aOf i), hB3eq (aOf j), overlap_unnorm_of_dephased (hu3 _) (hu3 _)] at hov
      have hsum0 : Complex.normSq (∑ r : Coord, star (v3 (aOf i) r) * v3 (aOf j) r) = 0 := by linarith
      rw [← haOf i, ← haOf j]
      exact edge_ortho (hir3 (aOf i)) (hir3 (aOf j)) (fun h => hne (hB3_inj h))
        (hrect3 (aOf i)) (hrect3 (aOf j)) hsum0
    · intro i j hij; exact gEmb.strictMono hij
    · intro i; exact hbOf i ▸ hidx4 (bOf i)
    · intro i; exact testBit_allMask (hbOf i ▸ hidx4 (bOf i))
    · intro i j hij
      have hne : bOf i ≠ bOf j := fun h => absurd (hbOf_inj h) (ne_of_lt hij)
      have hinner0 : inner ℂ (B4 (bOf i)) (B4 (bOf j)) = 0 := by
        have := orthonormal_iff_ite.mp hB4o (bOf i) (bOf j)
        simpa [hne] using this
      have hov : Complex.normSq (inner ℂ (B4 (bOf i)) (B4 (bOf j))) = 0 := by simp [hinner0]
      rw [hB4eq (bOf i), hB4eq (bOf j), overlap_unnorm_of_dephased (hu4 _) (hu4 _)] at hov
      have hsum0 : Complex.normSq (∑ r : Coord, star (v4 (bOf i) r) * v4 (bOf j) r) = 0 := by linarith
      rw [← hbOf i, ← hbOf j]
      exact edge_ortho (hir4 (bOf i)) (hir4 (bOf j)) (fun h => hne (hB4_inj h))
        (hrect4 (bOf i)) (hrect4 (bOf j)) hsum0
    · intro i j
      have hov := hB34 (aOf i) (bOf j)
      rw [hB3eq (aOf i), hB4eq (bOf j), overlap_unnorm_of_dephased (hu3 _) (hu4 _)] at hov
      have hsum6 : Complex.normSq (∑ r : Coord, star (v3 (aOf i) r) * v4 (bOf j) r) = 6 := by linarith
      rw [← haOf i, ← hbOf j]
      exact edge_unb (hir3 (aOf i)) (hir4 (bOf j)) (h34_disj (aOf i) (bOf j))
        (hrect3 (aOf i)) (hrect4 (bOf j)) hsum6
  simp [checkNoBipartite6Clique, hFound] at hNoClique

end

end MUBN6Full

#print axioms MUBN6Full.coverTree_sound
#print axioms MUBN6Full.triangleExterior_sound
#print axioms MUBN6Full.fourierDita_perturbation_inCollarBox
#print axioms MUBN6Full.hasFourMUBExtension_of_matrixFamily
#print axioms MUBN6Full.certifiedRay_sound
#print axioms MUBN6Full.quartetExclusion_sound
