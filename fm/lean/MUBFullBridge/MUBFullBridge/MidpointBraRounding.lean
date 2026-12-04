import MUBFullBridge.BraPerturbation
import MUBFullBridge.MatrixEvidence
import MUBFullBridge.WitnessMatrixBounds

/-!
The 48 proposed Gaussian integers in the midpoint bra are compared with the actual
equal-sign rays. An independent rational enclosure of their entries uses the exact
Cayley midpoint and rational bounds for √2/2 and √3/2. The comparison sums all 96
squared real component errors before bounding the Euclidean operator norm.
-/

namespace MUBFullBridge.MidpointBraRounding

open QuaternionicBridge MatrixEvidence
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

private structure Ball where
  center : ℚ
  radius : ℚ

private def Ball.holds (b : Ball) (x : ℝ) : Prop := |x - (b.center : ℝ)| ≤ b.radius

private def Ball.exact (q : ℚ) : Ball := ⟨q,0⟩
private def Ball.neg (a : Ball) : Ball := ⟨-a.center,a.radius⟩
private def Ball.add (a b : Ball) : Ball := ⟨a.center+b.center,a.radius+b.radius⟩
private def Ball.mul (a b : Ball) : Ball :=
  ⟨a.center*b.center, a.radius*b.radius + |a.center| * b.radius + a.radius * |b.center|⟩

private theorem Ball.exact_holds (q : ℚ) : (Ball.exact q).holds (q : ℝ) := by
  simp [Ball.holds,Ball.exact]

private theorem Ball.neg_holds {a : Ball} {x : ℝ} (hx : a.holds x) : a.neg.holds (-x) := by
  unfold Ball.holds at *
  simp only [Ball.neg,Rat.cast_neg]
  rw [show -x - -(a.center:ℝ) = -(x - a.center) by ring, abs_neg]
  exact hx

private theorem Ball.add_holds {a b : Ball} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) :
    (a.add b).holds (x+y) := by
  unfold Ball.holds at *
  simp only [Ball.add,Rat.cast_add]
  rw [show x+y-(a.center+b.center) = (x-a.center)+(y-b.center) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

private theorem Ball.mul_holds {a b : Ball} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) :
    (a.mul b).holds (x*y) := by
  unfold Ball.holds at *
  simp only [Ball.mul,Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
  rw [show x*y-(a.center*b.center) =
    ((x-a.center)*(y-b.center) + a.center*(y-b.center)) + (x-a.center)*b.center by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private abbrev Box := Ball × Ball

private def Box.holds (b : Box) (z : ℂ) := b.1.holds z.re ∧ b.2.holds z.im
private def Box.neg (a : Box) : Box := (a.1.neg,a.2.neg)
private def Box.bar (a : Box) : Box := (a.1,a.2.neg)
private def Box.mul (a b : Box) : Box :=
  ((a.1.mul b.1).add (a.2.mul b.2).neg,(a.1.mul b.2).add (a.2.mul b.1))

private theorem Box.neg_holds {a : Box} {x : ℂ} (hx : a.holds x) : a.neg.holds (-x) :=
  ⟨Ball.neg_holds hx.1, Ball.neg_holds hx.2⟩

private theorem Box.bar_holds {a : Box} {x : ℂ} (hx : a.holds x) : a.bar.holds (conj x) :=
  ⟨hx.1, Ball.neg_holds hx.2⟩

private theorem Box.mul_holds {a b : Box} {x y : ℂ} (hx : a.holds x) (hy : b.holds y) :
    (a.mul b).holds (x*y) := by
  dsimp only [Box.mul,Box.holds]
  exact ⟨by simpa only [Complex.mul_re,sub_eq_add_neg] using
        Ball.add_holds (Ball.mul_holds hx.1 hy.1) (Ball.neg_holds (Ball.mul_holds hx.2 hy.2)),
    Ball.add_holds (Ball.mul_holds hx.1 hy.2) (Ball.mul_holds hx.2 hy.1)⟩

private def halfRoot (n : ℕ) : Ball :=
  ⟨((2*n+1 : ℕ) : ℚ) / (2*10^24), 1 / (2*10^24)⟩

private theorem halfRoot_holds (n k : ℕ) (hlo : (2*n)^2 ≤ k*10^48)
    (hhi : k*10^48 ≤ (2*(n+1))^2) : (halfRoot n).holds (Real.sqrt k / 2) := by
  have hl : (2*(n:ℝ))^2 ≤ k*10^48 := by exact_mod_cast hlo
  have hh : (k:ℝ)*10^48 ≤ (2*(n+1))^2 := by exact_mod_cast hhi
  have hs := Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hz := Real.sqrt_nonneg (k : ℝ)
  have h₁ : 2*(n:ℝ) ≤ 10^24*Real.sqrt k := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,hs]
    linarith only [hl]
  have h₂ : 10^24*Real.sqrt k ≤ 2*((n:ℝ)+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,hs]
    linarith only [hh]
  unfold Ball.holds halfRoot
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

private inductive Expr
  | zero | one | ii | input | axis | omega
  | neg (a : Expr)
  | mul (a b : Expr)
  | bar (a : Expr)

private noncomputable def Expr.exact (u : ℂ) : Expr → ℂ
  | .zero => 0
  | .one => 1
  | .ii => Complex.I
  | .input => u
  | .axis => ⟨0, Real.sqrt 2 / 2⟩
  | .omega => ⟨-1 / 2, -Real.sqrt 3 / 2⟩
  | .neg a => -a.exact u
  | .mul a b => a.exact u * b.exact u
  | .bar a => conj (a.exact u)

private def Expr.box (u : ℚ × ℚ) : Expr → Box
  | .zero => (.exact 0,.exact 0)
  | .one => (.exact 1,.exact 0)
  | .ii => (.exact 0,.exact 1)
  | .input => (.exact u.1,.exact u.2)
  | .axis => (.exact 0, halfRoot 707106781186547524400844)
  | .omega => (.exact (-1/2), (halfRoot 866025403784438646763723).neg)
  | .neg a => (a.box u).neg
  | .mul a b => (a.box u).mul (b.box u)
  | .bar a => (a.box u).bar

private noncomputable def toComplex (u : ℚ × ℚ) : ℂ := ⟨u.1,u.2⟩

private theorem Expr.box_holds (u : ℚ × ℚ) (e : Expr) : (e.box u).holds (e.exact (toComplex u)) := by
  induction e with
  | zero | one | ii => norm_num [Expr.box, Expr.exact, Box.holds, Ball.exact, Ball.holds]
  | input => exact ⟨Ball.exact_holds _,Ball.exact_holds _⟩
  | axis => exact ⟨by norm_num [Expr.box,Expr.exact,Ball.exact,Ball.holds],
      halfRoot_holds _ 2 (by decide) (by decide)⟩
  | omega =>
    constructor
    · norm_num [Expr.box,Expr.exact,Ball.exact,Ball.holds]
    · change (halfRoot 866025403784438646763723).neg.holds (-Real.sqrt 3 / 2)
      simpa only [neg_div,Nat.cast_ofNat] using Ball.neg_holds (halfRoot_holds 866025403784438646763723 3
        (by decide) (by decide))
  | neg _ h => exact Box.neg_holds h
  | bar _ h => exact Box.bar_holds h
  | mul _ _ h₁ h₂ => exact Box.mul_holds h₁ h₂

private def axisPhase (b : Bool) : Expr := if b then .ii else .one

private def parts (l n m : Bool) (k : Fin 6) : Expr × Expr :=
  let c := axisPhase l
  let signed := if n then Expr.axis.neg else Expr.axis
  let p := c.mul .axis
  let q := c.bar.mul .axis
  let u := Expr.input
  let v := (if l then Expr.one else Expr.omega).neg.mul u.bar
  let a := ![Expr.zero,c,u.mul signed,(u.mul p).neg,v.mul signed,v.mul p]
  let b := ![c.bar,Expr.zero,u.mul q,(u.mul signed).neg,(v.mul q).neg,(v.mul signed).neg]
  ((axisPhase m).mul (a k), (axisPhase m).mul (b k))

private def entry (l n : Bool) : Bool × Bool → Fin 6 ⊕ Fin 6 → Expr
  | (m,false), .inl k => (parts l n m k).1.bar
  | (m,false), .inr k => (parts l n m k).2
  | (m,true), .inl k => (parts l n m k).2.bar.neg
  | (m,true), .inr k => (parts l n m k).1

private theorem parts_exact (l n m : Bool) (k : Fin 6) (u : ℂ) :
    ((parts l n m k).1.exact u, (parts l n m k).2.exact u) =
      (equalSignA l n m u k, equalSignB l n m u k) := by
  fin_cases k <;> cases l <;> cases n <;> cases m <;> rfl

private theorem entry_exact (l n : Bool) (r : Bool × Bool) (c : Fin 6 ⊕ Fin 6) (u : ℂ) :
    (entry l n r c).exact u = equalSignBra l n u r c := by
  obtain ⟨m,j⟩ := r
  cases j <;> cases c with
    | inl k => first
      | exact congrArg (fun z : ℂ × ℂ => conj z.1) (parts_exact l n m k u)
      | exact congrArg (fun z : ℂ × ℂ => -conj z.2) (parts_exact l n m k u)
    | inr k => first
      | exact congrArg Prod.snd (parts_exact l n m k u)
      | exact congrArg Prod.fst (parts_exact l n m k u)

/-- Deposited arc order is family, sign, then chart. -/
def labels (arc : Nat) : Bool × Bool × CayleyChart :=
  (decide (4 ≤ arc), decide (2 ≤ arc%4), if arc%2 == 0 then .east else .west)

/-- Row-major symplectic indices of the Rust bra. -/
def rowLabel (i : Fin 4) : Bool × Bool := (decide (2 ≤ i.val), decide (i.val%2 = 1))
def colLabel (j : Fin 12) : Fin 6 ⊕ Fin 6 :=
  if j.val < 6 then .inl ⟨j.val%6, Nat.mod_lt _ (by decide)⟩
  else .inr ⟨j.val%6, Nat.mod_lt _ (by decide)⟩

/-- Decode a deposited grid coordinate as a rational. At the row's midpoint index
this is the exact phase parameter used to construct the proposed bra. -/
def midpoint (i : Nat) : ℚ := (i:ℚ)/16384 - 1

private def phaseQ (c : CayleyChart) (t : ℚ) : ℚ × ℚ :=
  let x := (1-t^2)/(1+t^2)
  let y := 2*t/(1+t^2)
  match c with
  | .east => (x,y)
  | .west => (-x,-y)

private theorem phaseQ_eq (c : CayleyChart) (t : ℚ) :
    toComplex (phaseQ c t) = cayley c (t:ℝ) := by
  cases c <;> apply Complex.ext
  all_goals dsimp [toComplex,phaseQ,cayley]; push_cast; rfl

private def Ball.error (a : Ball) (q : ℚ) : ℚ := a.radius + |a.center-q|

private theorem Ball.error_sound {a : Ball} {x : ℝ} (h : a.holds x) (q : ℚ) :
    |x-(q:ℝ)| ≤ (a.error q : ℝ) := by
  simp only [Ball.error, Rat.cast_add, Rat.cast_abs, Rat.cast_sub]
  rw [show x-(q:ℝ) = (x-a.center) + ((a.center:ℝ)-q) by ring]
  exact (abs_add_le ..).trans (add_le_add h le_rfl)

private def entryCost (b : Box) (z : Gauss) : ℚ :=
  let s := (CompactCover.scale : ℚ)
  (b.1.error (z.1/s))^2 + (b.2.error (z.2/s))^2

private noncomputable def scaled (z : Gauss) : ℂ :=
  ⟨(z.1 : ℝ)/CompactCover.scale,(z.2 : ℝ)/CompactCover.scale⟩

private theorem entryCost_sound {b : Box} {x : ℂ} (hx : b.holds x) (z : Gauss) :
    ‖x-scaled z‖^2 ≤ (entryCost b z : ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [entryCost,Rat.cast_add,Rat.cast_pow,Complex.sub_re,Complex.sub_im,scaled]
  have side {a : Ball} {v : ℝ} (hv : a.holds v) (i : Int) :
      (v-(i:ℝ)/CompactCover.scale)^2 ≤ ((a.error (i/(CompactCover.scale:ℚ)):ℚ):ℝ)^2 := by
    have h := Ball.error_sound hv (i/(CompactCover.scale:ℚ))
    push_cast at h
    nlinarith only [sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h) |>.mpr h, sq_abs (v-(i:ℝ)/CompactCover.scale)]
  nlinarith only [side hx.1 z.1, side hx.2 z.2]

/-- Exact squared-error comparison using the deposited scale and all row-major entries. -/
def roundCheck (arc mid : Nat) (a : Dense) (cap : Nat) : Bool :=
  let (l,n,c) := labels arc
  let u := phaseQ c (midpoint mid)
  let energy := ∑ i : Fin 4, ∑ j : Fin 12,
    entryCost ((entry l n (rowLabel i) (colLabel j)).box u) (a.get i.val j.val)
  decide (energy ≤ ((cap : ℚ)/CompactCover.scale)^2)

/-- Canonical exact midpoint evaluated on the two quaternionic bra rows of each ray. -/
noncomputable def physical (arc : Nat) (t : ℝ) : Matrix (Fin 4) (Fin 12) ℂ :=
  let (l,n,c) := labels arc
  fun i j => equalSignBra l n (cayley c t) (rowLabel i) (colLabel j)

/-- Euclidean operator bound for the integer bra checked against the physical midpoint. -/
theorem roundCheck_sound (arc mid : Nat) (a : Dense) (cap : Nat)
    (h : roundCheck arc mid a cap = true) :
    ‖physical arc (midpoint mid : ℝ) -
      WitnessMatrixBounds.eval CompactCover.scale (fun i j => a.get i.val j.val)‖ ≤
      (cap : ℝ)/CompactCover.scale := by
  obtain ⟨l,n,c,hlab⟩ : ∃ l n c, labels arc = (l,n,c) := ⟨_,_,_,rfl⟩
  simp only [roundCheck,hlab,decide_eq_true_eq] at h
  let u := phaseQ c (midpoint mid)
  let cost (i : Fin 4) (j : Fin 12) :=
    entryCost ((entry l n (rowLabel i) (colLabel j)).box u) (a.get i.val j.val)
  have total : ∑ i, ∑ j, cost i j ≤ ((cap : ℚ)/CompactCover.scale)^2 := h
  have totalR : ∑ i, ∑ j, (cost i j : ℝ) ≤ ((cap : ℝ)/CompactCover.scale)^2 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr total
    push_cast at hcast
    exact hcast
  apply WitnessMatrixBounds.op_le_of_energy _ (by positivity)
  apply le_trans _ totalR
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  have hb := (entry l n (rowLabel i) (colLabel j)).box_holds u
  rw [entry_exact, show toComplex u = cayley c (midpoint mid : ℝ) from phaseQ_eq ..] at hb
  apply le_trans _ (entryCost_sound hb (a.get i.val j.val))
  apply le_of_eq
  congr 2
  simp only [physical,hlab]
  change _ - WitnessMatrixBounds.point _ / (CompactCover.scale:ℂ) = _ - scaled _
  congr 1
  apply Complex.ext <;> simp [WitnessMatrixBounds.point, scaled,Complex.div_natCast_re,Complex.div_natCast_im]

#print axioms roundCheck_sound

private theorem rowLabel_injective : Function.Injective rowLabel := by decide

private theorem colLabel_sum (g : Fin 6 ⊕ Fin 6 → ℂ) : ∑ j, g (colLabel j) = ∑ j, g j := by
  have h : ∀ j : Fin 12, colLabel j = (finSumFinEquiv : Fin 6 ⊕ Fin 6 ≃ Fin 12).symm j := by
    decide
  simpa only [h] using (finSumFinEquiv : Fin 6 ⊕ Fin 6 ≃ Fin 12).symm.sum_comp g

/-- Exact squared operator variation in the producer's row and column order. -/
theorem physical_variation_sq (arc : Nat) (t s : ℝ) :
    ‖physical arc t - physical arc s‖^2 =
      16*(t-s)^2/((1+t^2)*(1+s^2)) := by
  obtain ⟨l,n,c,hlab⟩ : ∃ l n c, labels arc = (l,n,c) := ⟨_,_,_,rfl⟩
  let u := cayley c t
  let v := cayley c s
  let A := physical arc t - physical arc s
  let a := 4*(Complex.normSq (u-v) : ℂ)
  have hAA : A*Aᴴ = Matrix.diagonal (fun _ : Fin 4 => a) := by
    ext i j
    simp only [A,Matrix.mul_apply,Matrix.conjTranspose_apply,physical,hlab,
      Complex.star_def,Matrix.diagonal_apply]
    change (∑ k : Fin 12, (equalSignBra l n u (rowLabel i) (colLabel k) -
      equalSignBra l n v (rowLabel i) (colLabel k)) * conj (equalSignBra l n u (rowLabel j)
      (colLabel k) - equalSignBra l n v (rowLabel j) (colLabel k))) = _
    rw [colLabel_sum (fun k => (equalSignBra l n u (rowLabel i) k -
      equalSignBra l n v (rowLabel i) k) * conj (equalSignBra l n u (rowLabel j) k -
      equalSignBra l n v (rowLabel j) k))]
    simpa only [rowLabel_injective.eq_iff] using equalSignBra_delta_gram l n u v (rowLabel i) (rowLabel j)
  calc
    ‖A‖^2 = ‖Aᴴ‖ * ‖Aᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose,pow_two]
    _ = ‖Aᴴᴴ*Aᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ).symm
    _ = 4*Complex.normSq (u-v) := by
      rw [Matrix.conjTranspose_conjTranspose,hAA,Matrix.l2_opNorm_diagonal,pi_norm_const]
      norm_num [a,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]
    _ = _ := by rw [Complex.normSq_eq_norm_sq,cayley_chord_sq]; ring

private def nearestZero (a b : ℚ) : ℚ := max 0 (max a (-b))

/-- Compare the remaining perturbation budget after midpoint rounding with the
squared chord bound, uniformly over the closed cell. -/
def deltaCheck (lo mid hi round cap : Nat) : Bool :=
  let a := midpoint lo
  let b := midpoint hi
  let s := midpoint mid
  let d := nearestZero a b
  let room := (cap:ℚ)/CompactCover.scale - (round:ℚ)/CompactCover.scale
  decide (2*s = a+b ∧ 0 ≤ room ∧ 16*((b-a)/2)^2 ≤ room^2*(1+d^2)*(1+s^2))

/-- The integer midpoint certificate and the rational chord comparison together
bound the physical bra throughout the cell, including both endpoints. -/
theorem deltaCheck_sound (arc lo mid hi : Nat) (a0 : Dense) (round cap : Nat)
    (hr : roundCheck arc mid a0 round = true) (hd : deltaCheck lo mid hi round cap = true)
    {t : ℝ} (ht : (midpoint lo : ℝ) ≤ t ∧ t ≤ (midpoint hi : ℝ)) :
    ‖physical arc t - WitnessMatrixBounds.eval CompactCover.scale (fun i j => a0.get i.val j.val)‖ ≤
      (cap:ℝ)/CompactCover.scale := by
  let a : ℝ := midpoint lo
  let b : ℝ := midpoint hi
  let s : ℝ := midpoint mid
  let d : ℝ := max 0 (max a (-b))
  let room : ℝ := (cap:ℝ)/CompactCover.scale - (round:ℝ)/CompactCover.scale
  have hc := of_decide_eq_true hd
  change 2*midpoint mid = midpoint lo+midpoint hi ∧ _ at hc
  obtain ⟨hmid,hroom,hcost⟩ := hc
  have hm : 2*s = a+b := by
    have hc := congrArg (fun q : ℚ => (q : ℝ)) hmid
    push_cast at hc
    exact hc
  have hn : 0 ≤ room := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hroom
    push_cast at hc
    exact hc
  have he : 16*((b-a)/2)^2 ≤ room^2*(1+d^2)*(1+s^2) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hcost
    dsimp only [nearestZero] at hc
    push_cast at hc
    exact hc
  have hab : |t-s| ≤ (b-a)/2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd0 : 0 ≤ d := le_max_left ..
  have hdt : d ≤ |t| := max_le (abs_nonneg _) (max_le (ht.1.trans (le_abs_self t))
    (le_trans (neg_le_neg ht.2) (neg_le_abs t)))
  have hd2 : d^2 ≤ t^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hd0 (abs_nonneg t)).mpr hdt
  have hdiff : (t-s)^2 ≤ ((b-a)/2)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hab)).mpr hab
  have hv : ‖physical arc t - physical arc s‖ ≤ room := by
    apply (sq_le_sq₀ (norm_nonneg _) hn).mp
    rw [physical_variation_sq]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      16*(t-s)^2 ≤ 16*((b-a)/2)^2 := by linarith only [hdiff]
      _ ≤ room^2*(1+d^2)*(1+s^2) := he
      _ ≤ room^2*((1+t^2)*(1+s^2)) := by
        rw [← mul_assoc]
        gcongr
  have hb := roundCheck_sound arc mid a0 round hr
  calc
    _ ≤ ‖physical arc t - physical arc s‖ +
      ‖physical arc s - WitnessMatrixBounds.eval CompactCover.scale (fun i j => a0.get i.val j.val)‖ :=
        by simpa only [dist_eq_norm] using dist_triangle (physical arc t) (physical arc s)
             (WitnessMatrixBounds.eval CompactCover.scale (fun i j => a0.get i.val j.val))
    _ ≤ room + (round:ℝ)/CompactCover.scale := add_le_add hv hb
    _ = _ := sub_add_cancel _ _

#print axioms physical_variation_sq
#print axioms deltaCheck_sound

end MUBFullBridge.MidpointBraRounding
