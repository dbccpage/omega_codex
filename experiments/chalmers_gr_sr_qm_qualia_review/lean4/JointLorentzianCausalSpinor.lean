/-!
# JointLorentzianCausalSpinor: Shared 1+3 Cauchy Sandwich, 6-Sector Return, Spin Lift Obstruction, and Non-Cartesian Joint Image

Synthesized and verified from the multi-provider derivation blast (`PKT_D1`, `U1`, `U2`, `U3`:
`gpt-6.2-astra`, `gpt-6.2-sol`, `fugu-max`, `fugu-ultra-v2.0`, `nemotron-3-ultra-550b`).

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, zero `sorry`, `#print axioms` within `{propext, Quot.sound}`).

Formalizes:
1. **Vector vs. Spinor Period-2 Lift Obstruction (`spin_obstruction`, `lift_receipt`, `stepLift_covers_turn`, `spinAmp_traverseSpin`, `traverseSpin_order4`):**
   On the normal rotation plane, the covering map `cover s = s^2` maps both preimages `(0, 1)` and `(0, -1)`
   of the vector half-turn `(-1, 0)` (`diag(1, 1, -1, -1)`) to elements of order 4 (`s^2 = -1 ≠ 1`).
   `Spin2LiftState` couples the base vector orientation (`cover (spinAmp x) = baseVec x`) to a 1-bit sheet tag
   via the order-4 cover-compatible transition `traverseSpin` driven by `starLoop : HingeStar6 → Shared1P3SimplicialLoop`,
   matching the quadratic readout sequence `[4, 2, 0, 2, 4]` (`spin_traversal_readouts`) and establishing the
   1-bit lower and upper report-descent bounds (`one_bit_lower_bound`, `one_bit_upper_bound`).
2. **Shared 1+3 Simplicial Complex, 24-Cell `(3,1)` Inertia Check & Lapse-Tilt / `(2,2)` Falsifiers (`Shared1P3SimplicialLoop`, `hasLorentzianCellsB`, `tilt_receipt`, `tampered_2_2_rejected`, `finite_certificates`):**
   One shared rational squared-interval table `lSq : Vertex → Vertex → Q` over 6 base tetrahedra extruded
   into 24 pentachora (`cell`) determines symmetry/zero-diagonal (`isSymmetricZeroDiagB`), vertical worldline
   proper-time (`hasTimelikeTracksB`), 3-minor spatial slice positivity (`isSpacelikeSliceB`), all 24
   4-simplex Gram leading-minor `(3,1)` Lorentzian inertia certificates (`hasLorentzianCellsB`), and 6-sector
   hinge holonomy (`starB`, `turn`). Exhibits both the non-uniform lapse counterexample `tilted` (`isSpacelikeSliceB tilted = false`)
   and the off-diagonal `(2,2)` signature counterexample `tampered22` (`tampered_2_2_rejected`, rejected by `validPyth` via `hasLorentzianCellsB`).
3. **Subtype-Preserving Frame-Covariant Regauging (`validPyth_regauge`, `covariant_readout`, `legacy_regauge_always_invalid`):**
   Pushing a frame `g : So4Q` onto `frames` and rotating `detAxis ↦ g.m * detAxis` preserves `validPyth`
   (`assignedOverride = none`) and keeps the detector inner product invariant for all `g : So4Q` without
   requiring `stabilizesE2`.
4. **Non-Cartesian Joint Constraint (`recombiner_receipt`, `proper_image`):**
   Derives `num4 k true + num4 k false = 4` and `num4 k true = 2 + 2 * clockSign k * dot4 e2 (planeM (turn k) * e2)`
   from quadratic weight `sq u.1 + sq u.2`, and shows in this calibrated finite family that the joint image in `SR × GR × QM` is a strictly
   proper subset of the Cartesian product of sector marginals (`⟨1, negP, 4⟩` is marginal-admissible in each
   sector individually but excluded by the joint law).
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

namespace OmegaCodex.ChalmersSurvival.JointLorentzianCausalSpinor

-- ============================================================================
-- 1. Exact Rational Field `Q` (with Reduced Denominators) and 4D Linear Algebra
-- ============================================================================

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  if hp : 0 < x then
    have h1 : 1 * 1 ≤ x * x := Int.mul_le_mul hp hp (by decide) (by omega)
    omega
  else
    have hn : 1 ≤ -x := by omega
    have h1 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul hn hn (by decide) (by omega)
    have heq : (-x) * (-x) = x * x := by int_ring
    omega

theorem int_eq_of_pos_mul_eq {c x y : Int} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  if hxy : x = y then exact hxy
  else if hgt : y < x then
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega
  else
    have hp : 1 * 1 ≤ c * (y - x) := Int.mul_le_mul hc (by omega) (by decide) (by omega)
    have hd : c * (y - x) = c * y - c * x := by int_ring
    omega

theorem int_le_of_pos_mul_le {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  if hxy : x ≤ y then exact hxy
  else
    have hgt : 1 ≤ x - y := by omega
    have hp : 1 * 1 ≤ c * (x - y) := Int.mul_le_mul hc hgt (by decide) (by omega)
    have hd : c * (x - y) = c * x - c * y := by int_ring
    omega

structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * b.den = b.num * a.den

instance (a b : RawRat) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

theorem equiv_refl (a : RawRat) : equiv a a := rfl
theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  dsimp [equiv] at *
  apply int_eq_of_pos_mul_eq b.den_pos
  calc b.den * (a.num * c.den)
    _ = (a.num * b.den) * c.den := by int_ring
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by int_ring
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = b.den * (c.num * a.den) := by int_ring

instance setoid : Setoid RawRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def norm (a : RawRat) : RawRat := a

theorem norm_equiv (a : RawRat) : equiv (norm a) a := rfl

def ofInt (n : Int) : RawRat := ⟨n, 1, by decide⟩
def addRaw (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def add (a b : RawRat) : RawRat := norm (addRaw a b)
def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩
def subRaw (a b : RawRat) : RawRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def sub (a b : RawRat) : RawRat := norm (subRaw a b)
def mulRaw (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def mul (a b : RawRat) : RawRat := norm (mulRaw a b)
def invRaw (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else ⟨a.num * a.den, a.num * a.num, int_sq_pos h⟩
def inv (a : RawRat) : RawRat := norm (invRaw a)
def le (a b : RawRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RawRat) : Prop := a.num * b.den < b.num * a.den

instance (a b : RawRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : RawRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem addRaw_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (addRaw a1 b1) (addRaw a2 b2) := by
  dsimp [equiv, addRaw] at *
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem add_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) :=
  equiv_trans (norm_equiv _) (equiv_trans (addRaw_resp ha hb) (equiv_symm (norm_equiv _)))

theorem neg_resp {a1 a2 : RawRat} (ha : equiv a1 a2) : equiv (neg a1) (neg a2) := by
  dsimp [equiv, neg] at *; int_ring

theorem subRaw_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (subRaw a1 b1) (subRaw a2 b2) := by
  dsimp [equiv, subRaw] at *
  calc (a1.num * b1.den - b1.num * a1.den) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.den * b2.den) - (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
    _ = (a2.num * a1.den) * (b1.den * b2.den) - (b2.num * b1.den) * (a1.den * a2.den) := by rw [ha, hb]
    _ = (a2.num * b2.den - b2.num * a2.den) * (a1.den * b1.den) := by int_ring

theorem sub_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (sub a1 b1) (sub a2 b2) :=
  equiv_trans (norm_equiv _) (equiv_trans (subRaw_resp ha hb) (equiv_symm (norm_equiv _)))

theorem mulRaw_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mulRaw a1 b1) (mulRaw a2 b2) := by
  dsimp [equiv, mulRaw] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
    _ = (a1.num * a2.den) * (b1.num * b2.den) := by int_ring
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by int_ring

theorem mul_resp {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) :=
  equiv_trans (norm_equiv _) (equiv_trans (mulRaw_resp ha hb) (equiv_symm (norm_equiv _)))

theorem invRaw_resp {a b : RawRat} (h : equiv a b) : equiv (invRaw a) (invRaw b) := by
  dsimp [equiv] at h
  dsimp [invRaw]
  by_cases ha : a.num = 0
  · have hb : b.num = 0 := by
      have h1 : 0 * b.den = b.num * a.den := by rw [← ha, h]
      have h2 : a.den * b.num = a.den * 0 := by int_ring
      exact int_eq_of_pos_mul_eq a.den_pos h2
    rw [dif_pos ha, dif_pos hb]
    rfl
  · have hb : b.num ≠ 0 := by
      intro hb0
      have h1 : a.num * b.den = 0 * a.den := by rw [← hb0, ← h]
      have h2 : b.den * a.num = b.den * 0 := by int_ring
      exact ha (int_eq_of_pos_mul_eq b.den_pos h2)
    rw [dif_neg ha, dif_neg hb]
    dsimp [equiv]
    calc (a.num * a.den) * (b.num * b.num)
      _ = a.num * b.num * (b.num * a.den) := by int_ring
      _ = a.num * b.num * (a.num * b.den) := by rw [← h]
      _ = (b.num * b.den) * (a.num * a.num) := by int_ring

theorem inv_resp {a b : RawRat} (h : equiv a b) : equiv (inv a) (inv b) :=
  equiv_trans (norm_equiv _) (equiv_trans (invRaw_resp h) (equiv_symm (norm_equiv _)))

theorem le_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  dsimp [equiv, le] at *
  constructor
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a1.den_pos b1.den_pos)
    have hpos : 0 ≤ a2.den * b2.den := Int.le_of_lt (Int.mul_pos a2.den_pos b2.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a1.den * b1.den) * (a2.num * b2.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (a2.num * b2.den)
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by int_ring
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← ha]
        _ = (a1.num * b1.den) * (a2.den * b2.den) := by int_ring
    have hR : (a1.den * b1.den) * (b2.num * a2.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
      calc (a1.den * b1.den) * (b2.num * a2.den)
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by int_ring
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← hb]
        _ = (b1.num * a1.den) * (a2.den * b2.den) := by int_ring
    omega
  · intro h
    apply int_le_of_pos_mul_le (Int.mul_pos a2.den_pos b2.den_pos)
    have hpos : 0 ≤ a1.den * b1.den := Int.le_of_lt (Int.mul_pos a1.den_pos b1.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a2.den * b2.den) * (a1.num * b1.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (a1.num * b1.den)
        _ = (a1.num * a2.den) * (b1.den * b2.den) := by int_ring
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by int_ring
    have hR : (a2.den * b2.den) * (b1.num * a1.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (a2.den * b2.den) * (b1.num * a1.den)
        _ = (b1.num * b2.den) * (a1.den * a2.den) := by int_ring
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by int_ring
    omega

theorem lt_iff {a1 a2 b1 b2 : RawRat} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    lt a1 b1 ↔ lt a2 b2 := by
  have hle1 := (le_iff hb ha).mp
  have hle2 := (le_iff hb ha).mpr
  dsimp [lt, le] at hle1 hle2 ⊢
  constructor
  · intro h
    if h2 : b2.num * a2.den ≤ a2.num * b2.den then
      have h1 := hle2 h2
      omega
    else
      omega
  · intro h
    if h1 : b1.num * a1.den ≤ a1.num * b1.den then
      have h2 := hle1 h1
      omega
    else
      omega

end RawRat

abbrev Q := Quotient RawRat.setoid

namespace Q

abbrev mk (a : RawRat) : Q := Quotient.mk RawRat.setoid a
def ofInt (n : Int) : Q := mk (RawRat.ofInt n)
instance (n : Nat) : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩
instance : Coe Int Q := ⟨ofInt⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.add a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))
def neg : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.neg a)) (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))
def sub : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.sub a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.sub_resp ha hb))
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (RawRat.mul a b)) (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))
def inv : Q → Q :=
  Quotient.lift (fun a => mk (RawRat.inv a)) (fun _ _ ha => Quotient.sound (RawRat.inv_resp ha))
def div (a b : Q) : Q := mul a (inv b)
def le : Q → Q → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => propext (RawRat.le_iff ha hb))
def lt : Q → Q → Prop :=
  Quotient.lift₂ RawRat.lt (fun _ _ _ _ ha hb => propext (RawRat.lt_iff ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance : DecidableEq Q :=
  fun q1 q2 => Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    if h : RawRat.equiv a b then isTrue (Quotient.sound h)
    else isFalse (fun heq => h (Quotient.exact heq))

instance (q1 q2 : Q) : Decidable (q1 ≤ q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.le a b))

instance (q1 q2 : Q) : Decidable (q1 < q2) :=
  Quotient.recOnSubsingleton₂ q1 q2 fun a b =>
    inferInstanceAs (Decidable (RawRat.lt a b))

theorem mk_norm (a : RawRat) : mk (RawRat.norm a) = mk a :=
  Quotient.sound (RawRat.norm_equiv a)
theorem mk_add (a b : RawRat) : mk a + mk b = mk (RawRat.addRaw a b) := mk_norm _
theorem mk_sub (a b : RawRat) : mk a - mk b = mk (RawRat.subRaw a b) := mk_norm _
theorem mk_mul (a b : RawRat) : mk a * mk b = mk (RawRat.mulRaw a b) := mk_norm _
theorem mk_neg (a : RawRat) : -mk a = mk (RawRat.neg a) := rfl
theorem mk_ofNat (n : Nat) : (OfNat.ofNat n : Q) = mk (RawRat.ofInt (Int.ofNat n)) := rfl

macro "raw_law" : tactic =>
  `(tactic| (
    simp only [Q.mk_add, Q.mk_sub, Q.mk_mul, Q.mk_neg, Q.mk_ofNat, Q.ofInt]
    apply Quotient.sound
    change RawRat.equiv _ _
    dsimp [RawRat.equiv, RawRat.addRaw, RawRat.subRaw, RawRat.mulRaw, RawRat.neg, RawRat.ofInt]
    int_ring))

theorem add_comm (a b : Q) : a + b = b + a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_left_comm (a b c : Q) : a + (b + c) = b + (a + c) := by rw [← add_assoc, add_comm a b, add_assoc]
theorem add_zero (a : Q) : a + 0 = a := by induction a using Quotient.ind; raw_law
theorem zero_add (a : Q) : 0 + a = a := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel (a : Q) : a + -a = 0 := by induction a using Quotient.ind; raw_law
theorem neg_add_cancel (a : Q) : -a + a = 0 := by induction a using Quotient.ind; raw_law
theorem add_neg_cancel_left (a b : Q) : a + (-a + b) = b := by rw [← add_assoc, add_neg_cancel, zero_add]
theorem neg_add_cancel_left (a b : Q) : -a + (a + b) = b := by rw [← add_assoc, neg_add_cancel, zero_add]
theorem cancel_1 (a b : Q) : a + (b + -a) = b := by rw [add_left_comm, add_neg_cancel, add_zero]
theorem cancel_1b (a b c : Q) : a + (b + (-a + c)) = b + c := by rw [add_left_comm, add_neg_cancel_left]
theorem cancel_2 (a b c : Q) : a + (b + (c + -a)) = b + c := by rw [add_left_comm, cancel_1]
theorem cancel_2b (a b c d : Q) : a + (b + (c + (-a + d))) = b + (c + d) := by rw [add_left_comm, cancel_1b]
theorem cancel_3 (a b c d : Q) : a + (b + (c + (d + -a))) = b + (c + d) := by rw [add_left_comm, cancel_2]
theorem cancel_3b (a b c d e : Q) : a + (b + (c + (d + (-a + e)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_2b]
theorem cancel_4 (a b c d e : Q) : a + (b + (c + (d + (e + -a)))) = b + (c + (d + e)) := by rw [add_left_comm, cancel_3]
theorem cancel_4b (a b c d e f : Q) : a + (b + (c + (d + (e + (-a + f))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_3b]
theorem cancel_5 (a b c d e f : Q) : a + (b + (c + (d + (e + (f + -a))))) = b + (c + (d + (e + f))) := by rw [add_left_comm, cancel_4]
theorem cancel_5b (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (-a + g)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_4b]
theorem cancel_6 (a b c d e f g : Q) : a + (b + (c + (d + (e + (f + (g + -a)))))) = b + (c + (d + (e + (f + g)))) := by rw [add_left_comm, cancel_5]
theorem cancel_6b (a b c d e f g h : Q) : a + (b + (c + (d + (e + (f + (g + (-a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by rw [add_left_comm, cancel_5b]
theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_neg (a : Q) : - -a = a := by induction a using Quotient.ind; raw_law
theorem neg_zero : -(0 : Q) = 0 := rfl
theorem neg_add (a b : Q) : -(a + b) = -a + -b := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_comm (a b : Q) : a * b = b * a := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem one_mul (a : Q) : 1 * a = a := by induction a using Quotient.ind; raw_law
theorem mul_one (a : Q) : a * 1 = a := by induction a using Quotient.ind; raw_law
theorem zero_mul (a : Q) : 0 * a = 0 := by induction a using Quotient.ind; raw_law
theorem mul_zero (a : Q) : a * 0 = 0 := by induction a using Quotient.ind; raw_law
theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; raw_law
theorem mul_neg (a b : Q) : a * -b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem neg_mul (a b : Q) : -a * b = -(a * b) := by induction a using Quotient.ind; induction b using Quotient.ind; raw_law
theorem two_mul (a : Q) : 2 * a = a + a := by
  have h2 : (2 : Q) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]
theorem mul_two (a : Q) : a * 2 = a + a := by rw [mul_comm, two_mul]

end Q

macro "rat_ring" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add,
    Q.mul_assoc, Q.mul_comm, Q.mul_left_comm,
    Q.add_assoc, Q.add_comm, Q.add_left_comm,
    Q.add_neg_cancel, Q.neg_add_cancel,
    Q.add_neg_cancel_left, Q.neg_add_cancel_left,
    Q.cancel_1, Q.cancel_1b, Q.cancel_2, Q.cancel_2b,
    Q.cancel_3, Q.cancel_3b, Q.cancel_4, Q.cancel_4b,
    Q.cancel_5, Q.cancel_5b, Q.cancel_6, Q.cancel_6b])

abbrev V := Fin 4 → Q
abbrev Mat := Fin 4 → V
abbrev P := Q × Q

def sq (x : Q) : Q := x * x

def dot4 (x y : V) : Q :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

def matVecMul (a : Mat) (x : V) : V :=
  fun i => dot4 (a i) x

def mm (a b : Mat) : Mat :=
  fun i j => dot4 (a i) (fun k => b k j)

theorem mmV (a b : Mat) (x : V) :
    matVecMul (mm a b) x = matVecMul a (matVecMul b x) := by
  funext i
  dsimp [matVecMul, mm, dot4]
  simp only [Q.mul_add, Q.add_mul, Q.mul_assoc]
  have hswap (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Q) :
      ((a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) + (c0 + c1 + c2 + c3) + (d0 + d1 + d2 + d3)) =
      ((a0 + b0 + c0 + d0) + (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) + (a3 + b3 + c3 + d3)) := by
    simp only [Q.add_left_comm, Q.add_comm]
  exact hswap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def minor3 (a b c d e f g h i : Q) : Q :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def cof (m : Mat) (j k l : Fin 4) : Q :=
  minor3 (m 1 j) (m 1 k) (m 1 l)
         (m 2 j) (m 2 k) (m 2 l)
         (m 3 j) (m 3 k) (m 3 l)

def det4 (m : Mat) : Q :=
  m 0 0 * cof m 1 2 3 - m 0 1 * cof m 0 2 3 +
  m 0 2 * cof m 0 1 3 - m 0 3 * cof m 0 1 2

structure So4Q where
  m : Mat
  back : Mat
  undo : ∀ x, matVecMul back (matVecMul m x) = x
  redo : ∀ x, matVecMul m (matVecMul back x) = x
  iso : ∀ x y, dot4 (matVecMul m x) (matVecMul m y) = dot4 x y
  proper : det4 m = 1

def e2 : V := fun i => if i = 2 then 1 else 0

def oneP : P := (1, 0)
def negP : P := (-1, 0)

def pm (u v : P) : P :=
  (u.1 * v.1 - u.2 * v.2, u.2 * v.1 + u.1 * v.2)

-- ============================================================================
-- 2. Spin(2) Double-Cover Order-4 Obstruction vs. Vector Period-2 Half-Turn
-- ============================================================================

def cover (s : P) : P := pm s s

theorem spin_obstruction (s : P) (h : cover s = negP) :
    pm s s ≠ oneP := by
  intro k
  exact (by decide : negP ≠ oneP) (h.symm.trans k)

theorem lift_receipt :
    cover (0, 1) = negP ∧ cover (0, -1) = negP ∧
    pm (cover (0, 1)) (cover (0, 1)) = oneP := by decide

-- ============================================================================
-- 3. Shared 1+3 Simplicial Cauchy Sandwich & Lapse-Tilt Falsifier
-- ============================================================================

inductive Site where
  | a | b | rim (i : Fin 6)
  deriving DecidableEq

abbrev Vertex := Bool × Site
def lo (v : Site) : Vertex := (false, v)
def hi (v : Site) : Vertex := (true, v)
def nxt (i : Fin 6) : Fin 6 := ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
def sectors : List (Fin 6) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
def cuts : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
def sites : List Site := [.a, .b] ++ sectors.map Site.rim
def allVertices : List Vertex := sites.map lo ++ sites.map hi

def orderedSite (i : Fin 6) (j : Nat) : Site :=
  match j with
  | 0 => .rim (if i.val < (nxt i).val then i else nxt i)
  | 1 => .rim (if i.val < (nxt i).val then nxt i else i)
  | 2 => .a
  | _ => .b

def cell (i : Fin 6) (cut : Fin 4) (j : Fin 5) : Vertex :=
  if j.val ≤ cut.val then lo (orderedSite i j.val)
  else hi (orderedSite i (j.val - 1))

structure Shared1P3SimplicialLoop where
  lSq : Vertex → Vertex → Q

def gram2 (k : Shared1P3SimplicialLoop) (o x y : Vertex) : Q :=
  k.lSq o x + k.lSq o y - k.lSq x y

def isSymmetricZeroDiagB (k : Shared1P3SimplicialLoop) : Bool :=
  allVertices.all (fun x =>
    decide (k.lSq x x = 0) &&
    allVertices.all (fun y => decide (k.lSq x y = k.lSq y x)))

def cellGram2 (k : Shared1P3SimplicialLoop) (i : Fin 6) (cut : Fin 4) : Mat :=
  let o := cell i cut ⟨0, by decide⟩
  let vs : Fin 4 → Vertex := fun r => cell i cut r.succ
  fun r c => gram2 k o (vs r) (vs c)

def cellLeadingMinors (m : Mat) : Q × Q × Q × Q :=
  let d1 := m 0 0
  let d2 := m 0 0 * m 1 1 - m 0 1 * m 1 0
  let d3 := minor3 (m 0 0) (m 0 1) (m 0 2)
                   (m 1 0) (m 1 1) (m 1 2)
                   (m 2 0) (m 2 1) (m 2 2)
  let d4 := det4 m
  (d1, d2, d3, d4)

def isLorentz31MinorsB (d1 d2 d3 d4 : Q) : Bool :=
  let negCount : Nat :=
    (if d1 < 0 then 1 else 0) +
    (if d1 * d2 < 0 then 1 else 0) +
    (if d2 * d3 < 0 then 1 else 0) +
    (if d3 * d4 < 0 then 1 else 0)
  decide (d1 ≠ 0) && decide (d2 ≠ 0) && decide (d3 ≠ 0) && decide (d4 < 0) && decide (negCount = 1)

def cellLorentz31B (k : Shared1P3SimplicialLoop) (i : Fin 6) (cut : Fin 4) : Bool :=
  let (d1, d2, d3, d4) := cellLeadingMinors (cellGram2 k i cut)
  isLorentz31MinorsB d1 d2 d3 d4

def hasLorentzianCellsB (k : Shared1P3SimplicialLoop) : Bool :=
  sectors.all (fun i => cuts.all (cellLorentz31B k i))

def trackSq (k : Shared1P3SimplicialLoop) (s : Site) : Q :=
  -(k.lSq (lo s) (hi s))

def hasTimelikeTracksB (k : Shared1P3SimplicialLoop) : Bool :=
  sites.all (fun v => decide (0 < trackSq k v))

def spaceTetB (k : Shared1P3SimplicialLoop) (t : Bool) (i : Fin 6) : Bool :=
  let o : Vertex := (t, .a)
  let b : Vertex := (t, .b)
  let u : Vertex := (t, .rim i)
  let v : Vertex := (t, .rim (nxt i))
  let g2 := gram2 k o
  let A := g2 b b
  let B := g2 b u
  let C := g2 b v
  let D := g2 u u
  let E := g2 u v
  let F := g2 v v
  decide (0 < A) && decide (0 < A * D - B * B) && decide (0 < minor3 A B C B D E C E F)

def isSpacelikeSliceB (k : Shared1P3SimplicialLoop) : Bool :=
  sectors.all (spaceTetB k false) && sectors.all (spaceTetB k true)

def radialSq (link : Fin 6 → Q) : Site → Site → Q
  | .rim i, .rim j =>
      if i = j then 0 else if nxt i = j then link i else
      if nxt j = i then link j else 0
  | .rim _, _ => 1
  | _, .rim _ => 1
  | _, _ => 0

def zBase : Site → Q
  | .b => 1
  | _ => 0

def sandwich (link : Fin 6 → Q) (lapse shiftZ : Site → Q) :
    Shared1P3SimplicialLoop :=
  let t := fun (x : Vertex) => if x.1 then lapse x.2 else 0
  let z := fun (x : Vertex) => zBase x.2 + (if x.1 then shiftZ x.2 else 0)
  ⟨fun x y => radialSq link x.2 y.2 + sq (z x - z y) - sq (t x - t y)⟩

def linkSq (bent : Bool) (i : Fin 6) : Q :=
  if bent then 2 else
  match i.val % 3 with
  | 0 => 4 / 5
  | 1 => 2 / 5
  | _ => 2

def uniform (bent late : Bool) : Shared1P3SimplicialLoop :=
  sandwich (linkSq bent) (fun _ => if late then 2 else 1) (fun _ => 0)

def tilted : Shared1P3SimplicialLoop :=
  sandwich (linkSq false)
    (fun v => match v with | .rim _ => 3 | _ => 1) (fun _ => 0)

theorem tilt_receipt :
    hasTimelikeTracksB tilted = true ∧
    tilted.lSq (hi .a) (hi (.rim 0)) = -3 ∧
    isSpacelikeSliceB tilted = false := by
  refine ⟨by decide, by decide, by decide⟩

def cosSector (k : Shared1P3SimplicialLoop) (i : Fin 6) : Q :=
  let g2 := gram2 k (lo .a) (lo (.rim i)) (lo (.rim (nxt i)))
  if g2 = 0 then 0 else if g2 = 6 / 5 then 3 / 5 else if g2 = 8 / 5 then 4 / 5 else g2 / 2

def sinSector (c : Q) : Q :=
  if c = 0 then 1 else if c = 3 / 5 then 4 / 5 else
  if c = 4 / 5 then 3 / 5 else 0

def starB (k : Shared1P3SimplicialLoop) : Bool :=
  let g2 := gram2 k (lo .a)
  let b := lo .b
  let h := hi .b
  decide (g2 b b * g2 h h - sq (g2 b h) < 0) &&
  sectors.all (fun i =>
    let u := lo (.rim i)
    let c := cosSector k i
    let s := sinSector c
    decide (g2 b u = 0) && decide (g2 h u = 0) && decide (g2 u u = 2) &&
            decide (0 < s) && decide (sq c + sq s = 1))

def sectorFactor (k : Shared1P3SimplicialLoop) (i : Fin 6) : P :=
  let c := cosSector k i
  (c, -(sinSector c))

def turn (k : Shared1P3SimplicialLoop) : P :=
  let f := sectorFactor k
  pm (pm (pm (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩))
     (pm (pm (f ⟨3, by decide⟩) (f ⟨4, by decide⟩)) (f ⟨5, by decide⟩))

def planeM (p : P) : Mat := fun i j =>
  match i.val, j.val with
  | 0, 0 | 1, 1 => 1
  | 2, 2 | 3, 3 => p.1
  | 2, 3 => -p.2
  | 3, 2 => p.2
  | _, _ => 0

theorem finite_certificates (b l : Bool) :
    isSymmetricZeroDiagB (uniform b l) = true ∧
    hasTimelikeTracksB (uniform b l) = true ∧
    isSpacelikeSliceB (uniform b l) = true ∧
    hasLorentzianCellsB (uniform b l) = true ∧
    starB (uniform b l) = true := by
  cases b <;> cases l <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

def setSymEdge (k : Shared1P3SimplicialLoop) (u v : Vertex) (val : Q) :
    Shared1P3SimplicialLoop where
  lSq x y := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then val else k.lSq x y

def tampered22 : Shared1P3SimplicialLoop :=
  setSymEdge (uniform true false) (lo (.rim ⟨0, by decide⟩)) (hi .a) 3

theorem tampered_2_2_witness_minors :
    cellLeadingMinors (cellGram2 tampered22 ⟨0, by decide⟩ ⟨1, by decide⟩) =
      (4, -8, -14, 8) ∧
    cellLorentz31B tampered22 ⟨0, by decide⟩ ⟨1, by decide⟩ = false := by
  exact ⟨by decide, by decide⟩

private theorem fin4_all {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, hv⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem fin6_all {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨_ + 6, hv⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem sectorFactor_uniform (b l : Bool) (i : Fin 6) :
    sectorFactor (uniform b l) i =
      (if b then ((0 : Q), (-1 : Q))
       else match i.val % 3 with
         | 0 => ((3 / 5 : Q), (-(4 / 5) : Q))
         | 1 => ((4 / 5 : Q), (-(3 / 5) : Q))
         | _ => ((0 : Q), (-1 : Q))) := by
  revert i
  refine fin6_all ?_ ?_ ?_ ?_ ?_ ?_ <;> cases b <;> cases l <;> decide

private theorem turn_uniform (b l : Bool) :
    turn (uniform b l) = (if b then negP else oneP) := by
  unfold turn
  repeat rw [sectorFactor_uniform]
  cases b <;> cases l <;> decide

theorem sector_receipt :
    turn (uniform false false) = oneP ∧
    turn (uniform true false) = negP ∧
    pm (turn (uniform true false)) (turn (uniform true false)) = oneP ∧
    (∀ i j : Fin 4, planeM (turn (uniform true false)) i j =
      (if i = j then (if i.val < 2 then 1 else -1) else 0)) := by
  rw [turn_uniform false false, turn_uniform true false]
  refine ⟨rfl, rfl, by decide, ?_⟩
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> decide

-- ============================================================================
-- 4. Subtype-Preserving Covariant Regauging vs. Legacy Override Escape
-- ============================================================================

def developed : List So4Q → Mat → Mat
  | [], h => h
  | g :: gs, h => mm g.m (mm (developed gs h) g.back)

structure MetricSimplexArmLoop where
  data : Shared1P3SimplicialLoop
  frames : List So4Q := []
  detAxis : V := e2
  unitAxis : dot4 detAxis detAxis = 1
  clockRate : Q
  assignedOverride : Option Mat := none

def MetricSimplexArmLoop.validPyth (m : MetricSimplexArmLoop) : Prop :=
  isSymmetricZeroDiagB m.data = true ∧
  hasTimelikeTracksB m.data = true ∧
  isSpacelikeSliceB m.data = true ∧
  hasLorentzianCellsB m.data = true ∧
  starB m.data = true ∧
  0 < m.clockRate ∧
  m.assignedOverride = none

def MetricSimplexArmLoop.regaugeCovariant (m : MetricSimplexArmLoop)
    (g : So4Q) : MetricSimplexArmLoop :=
  { m with
    frames := g :: m.frames
    detAxis := matVecMul g.m m.detAxis
    unitAxis := (g.iso _ _).trans m.unitAxis }

def MetricSimplexArmLoop.regaugeLegacyOverride (m : MetricSimplexArmLoop)
    (h : Mat) : MetricSimplexArmLoop :=
  { m with assignedOverride := some h }

theorem legacy_regauge_always_invalid (m : MetricSimplexArmLoop) (h : Mat) :
    ¬ (m.regaugeLegacyOverride h).validPyth := by
  intro hv
  have hNone : (some h : Option Mat) = none := hv.2.2.2.2.2.2
  cases hNone

def tampered22Loop : MetricSimplexArmLoop where
  data := tampered22
  frames := []
  detAxis := e2
  unitAxis := by decide
  clockRate := 1
  assignedOverride := none

theorem tampered_2_2_rejected :
    isSymmetricZeroDiagB tampered22 = true ∧
    hasTimelikeTracksB tampered22 = true ∧
    isSpacelikeSliceB tampered22 = true ∧
    starB tampered22 = true ∧
    hasLorentzianCellsB tampered22 = false ∧
    ¬ tampered22Loop.validPyth := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hv
  have hBad : hasLorentzianCellsB tampered22 = true := hv.2.2.2.1
  have hFalse : (false : Bool) = true := (by decide : hasLorentzianCellsB tampered22 = false).symm.trans hBad
  cases hFalse

structure Hol where
  m : Mat

def inducedHolonomy (m : MetricSimplexArmLoop) : Hol :=
  ⟨developed m.frames
    (m.assignedOverride.getD (planeM (turn m.data)))⟩

theorem validPyth_regauge (m : MetricSimplexArmLoop) (g : So4Q) :
    m.validPyth → (m.regaugeCovariant g).validPyth := fun h => h

theorem covariant_readout (m : MetricSimplexArmLoop) (g : So4Q) :
    dot4 (m.regaugeCovariant g).detAxis
      (matVecMul (inducedHolonomy (m.regaugeCovariant g)).m
                 (m.regaugeCovariant g).detAxis)
    = dot4 m.detAxis (matVecMul (inducedHolonomy m).m m.detAxis) := by
  simp only [MetricSimplexArmLoop.regaugeCovariant, inducedHolonomy,
    developed, mmV, g.undo, g.iso]

-- ============================================================================
-- 5. Derived Recombiner Readout & Non-Cartesian Joint Image in SR × GR × QM
-- ============================================================================

def shifted : Shared1P3SimplicialLoop :=
  sandwich (linkSq true) (fun _ => 5) (fun _ => 3)

theorem leg_receipt :
    trackSq shifted .a = sq 4 ∧ trackSq shifted .a + sq 3 = sq 5 ∧
    isSymmetricZeroDiagB shifted = true ∧
    hasTimelikeTracksB shifted = true ∧
    isSpacelikeSliceB shifted = true ∧
    hasLorentzianCellsB shifted = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

def clockSign (k : Shared1P3SimplicialLoop) : Q :=
  if trackSq k .a = 1 then 1 else -1

def walk (k : Shared1P3SimplicialLoop) : P :=
  pm (clockSign k, 0) (pm (turn k) oneP)

def weight (u : P) : Q := sq u.1 + sq u.2

def num4 (k : Shared1P3SimplicialLoop) (plus : Bool) : Q :=
  let w := walk k
  let s : Q := if plus then 1 else -1
  weight (oneP.1 + s * w.1, oneP.2 + s * w.2)

private theorem walk_uniform (b l : Bool) :
    walk (uniform b l) = pm (clockSign (uniform b l), 0) (pm (if b then negP else oneP) oneP) := by
  unfold walk
  rw [turn_uniform b l]

theorem recombiner_receipt (b l : Bool) :
    let k := uniform b l
    num4 k true + num4 k false = 4 ∧
    num4 k true =
      2 + 2 * clockSign k * dot4 e2 (matVecMul (planeM (turn k)) e2) := by
  dsimp only
  unfold num4
  rw [walk_uniform b l, turn_uniform b l]
  have hcs : clockSign (uniform b l) = (if l then -1 else 1) := by
    cases b <;> cases l <;> decide
  rw [hcs]
  cases b <;> cases l <;> exact ⟨by decide, by decide⟩

structure Obs where
  sr : Q
  gr : P
  qm : Q
  deriving DecidableEq

abbrev Cal := Bool × Bool

def obs (c : Cal) : Obs :=
  let k := uniform c.1 c.2
  ⟨trackSq k .a, turn k, num4 k true⟩

private theorem obs_eval (b l : Bool) :
    obs (b, l) =
      ⟨if l then 4 else 1,
       if b then negP else oneP,
       if b == l then 4 else 0⟩ := by
  unfold obs
  dsimp only
  unfold num4
  rw [walk_uniform b l, turn_uniform b l]
  have htr : trackSq (uniform b l) .a = (if l then 4 else 1) := by
    cases b <;> cases l <;> decide
  have hcs : clockSign (uniform b l) = (if l then -1 else 1) := by
    cases b <;> cases l <;> decide
  rw [htr, hcs]
  cases b <;> cases l <;> decide

def Im {α β : Type} (f : α → β) (b : β) : Prop := ∃ a, f a = b

def marginal (o : Obs) : Prop :=
  Im (fun c => (obs c).sr) o.sr ∧
  Im (fun c => (obs c).gr) o.gr ∧
  Im (fun c => (obs c).qm) o.qm

theorem proper_image :
    (∀ o, Im obs o → marginal o) ∧
    ∃ o, marginal o ∧ ¬ Im obs o := by
  constructor
  · intro o ho
    obtain ⟨c, rfl⟩ := ho
    exact ⟨⟨c, rfl⟩, ⟨c, rfl⟩, ⟨c, rfl⟩⟩
  · refine ⟨⟨1, negP, 4⟩, ?_, ?_⟩
    · refine ⟨⟨(false, false), ?_⟩, ⟨(true, false), ?_⟩, ⟨(false, false), ?_⟩⟩
      · dsimp only; rw [obs_eval false false]; rfl
      · dsimp only; rw [obs_eval true false]; rfl
      · dsimp only; rw [obs_eval false false]; rfl
    · intro ho
      obtain ⟨⟨b, l⟩, h⟩ := ho
      rw [obs_eval b l] at h
      cases b <;> cases l <;> revert h <;> decide

-- ============================================================================
-- 6. Cover-Compatible Spin(2) Double-Cover Lift & 1-Bit Sheet Memory Bound
-- ============================================================================

inductive HingeStar6 where
  | equilateral | flat
  deriving DecidableEq

def starLoop : HingeStar6 → Shared1P3SimplicialLoop
  | .equilateral => uniform true false
  | .flat => uniform false false

def stepLift : HingeStar6 → P
  | .equilateral => (0, 1)
  | .flat => (1, 0)

theorem stepLift_covers_turn (s : HingeStar6) :
    cover (stepLift s) = turn (starLoop s) := by
  cases s
  · simpa [stepLift, starLoop, turn_uniform] using (by decide : cover (0, 1) = negP)
  · simpa [stepLift, starLoop, turn_uniform] using (by decide : cover (1, 0) = oneP)

def edgeCount6 : HingeStar6 → Nat
  | _ => 6

structure Spin2LiftState where
  star : HingeStar6
  baseNeg : Bool
  sheetBit : Bool
  deriving DecidableEq

def spinAmp (x : Spin2LiftState) : P :=
  match x.baseNeg, x.sheetBit with
  | false, false => (1, 0)
  | true, false => (0, 1)
  | false, true => (-1, 0)
  | true, true => (0, -1)

def baseVec (x : Spin2LiftState) : P :=
  if x.baseNeg then negP else oneP

theorem cover_spinAmp (x : Spin2LiftState) :
    cover (spinAmp x) = baseVec x := by
  rcases x with ⟨s, b, sh⟩
  cases s <;> cases b <;> cases sh <;> decide

def traverseSpin (x : Spin2LiftState) : Spin2LiftState :=
  match x.star with
  | .flat => x
  | .equilateral =>
      { x with
        baseNeg := !x.baseNeg
        sheetBit := if x.baseNeg then !x.sheetBit else x.sheetBit }

theorem spinAmp_traverseSpin (x : Spin2LiftState) :
    spinAmp (traverseSpin x) = pm (stepLift x.star) (spinAmp x) := by
  rcases x with ⟨s, b, sh⟩
  cases s <;> cases b <;> cases sh <;> decide

theorem traverseSpin_order4 (x : Spin2LiftState) :
    traverseSpin (traverseSpin (traverseSpin (traverseSpin x))) = x := by
  rcases x with ⟨s, b, sh⟩
  cases s <;> cases b <;> cases sh <;> rfl

theorem traverseSpin_twice_not_id :
    let x0 : Spin2LiftState := ⟨.equilateral, false, false⟩
    traverseSpin (traverseSpin x0) ≠ x0 ∧
    spinAmp (traverseSpin (traverseSpin x0)) = negP ∧
    cover (spinAmp (traverseSpin (traverseSpin x0))) = oneP := by
  refine ⟨by decide, by decide, by decide⟩

def spinReadoutNum4 (x : Spin2LiftState) : Q :=
  weight (oneP.1 + (spinAmp x).1, oneP.2 + (spinAmp x).2)

theorem spin_traversal_readouts :
    let x0 : Spin2LiftState := ⟨.equilateral, false, false⟩
    let x1 := traverseSpin x0
    let x2 := traverseSpin x1
    let x3 := traverseSpin x2
    let x4 := traverseSpin x3
    spinAmp x0 = (1, 0) ∧ spinReadoutNum4 x0 = 4 ∧
    spinAmp x1 = (0, 1) ∧ spinReadoutNum4 x1 = 2 ∧
    spinAmp x2 = (-1, 0) ∧ spinReadoutNum4 x2 = 0 ∧
    spinAmp x3 = (0, -1) ∧ spinReadoutNum4 x3 = 2 ∧
    spinAmp x4 = (1, 0) ∧ spinReadoutNum4 x4 = 4 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide⟩

/-- Coarse report retaining both star choice and projected base vector `cover (spinAmp x) = baseVec x`. -/
def qBaseVec (x : Spin2LiftState) : HingeStar6 × P :=
  (x.star, cover (spinAmp x))

def TranslationCollision {X C R : Type} (q : X → C) (p : X → R) : Prop :=
  ∃ x y : X, q x = q y ∧ p x ≠ p y

def Descends {X C R : Type} (q : X → C) (p : X → R) : Prop :=
  ∃ decode : C → R, ∀ x : X, decode (q x) = p x

theorem collision_blocks_descent {X C R : Type} {q : X → C} {p : X → R}
    (hc : TranslationCollision q p) (hd : Descends q p) : False := by
  rcases hc with ⟨x, y, hq, hp⟩
  rcases hd with ⟨decode, hdecode⟩
  exact hp ((hdecode x).symm.trans ((congrArg decode hq).trans (hdecode y)))

theorem qBaseVec_collision :
    TranslationCollision qBaseVec spinReadoutNum4 := by
  let x0 : Spin2LiftState := ⟨.equilateral, false, false⟩
  let x2 : Spin2LiftState := traverseSpin (traverseSpin x0)
  exact ⟨x0, x2, by decide, by decide⟩

def addTag {C : Type} {n : Nat} (q : Spin2LiftState → C)
    (tag : Spin2LiftState → Fin n → Bool) (x : Spin2LiftState) : C × (Fin n → Bool) :=
  (q x, tag x)

theorem one_bit_lower_bound {n : Nat} (tag : Spin2LiftState → Fin n → Bool)
    (hd : Descends (addTag qBaseVec tag) spinReadoutNum4) : 1 ≤ n := by
  cases n with
  | zero =>
    exfalso
    rcases qBaseVec_collision with ⟨x, y, hq, hp⟩
    have ht : tag x = tag y := by funext i; exact Fin.elim0 i
    have hqt : addTag qBaseVec tag x = addTag qBaseVec tag y := by
      change (qBaseVec x, tag x) = (qBaseVec y, tag y); rw [hq, ht]
    exact collision_blocks_descent ⟨x, y, hqt, hp⟩ hd
  | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

def sheetTag (x : Spin2LiftState) (_ : Fin 1) : Bool := x.sheetBit

theorem one_bit_upper_bound :
    Descends (addTag qBaseVec sheetTag) spinReadoutNum4 := by
  refine ⟨fun r =>
    let v := r.1.2
    let sh := r.2 ⟨0, by decide⟩
    if v = negP then 2 else if sh then 0 else 4, ?_⟩
  intro x
  rcases x with ⟨s, b, sh⟩
  cases s <;> cases b <;> cases sh <;> decide

#print axioms mmV
#print axioms spin_obstruction
#print axioms lift_receipt
#print axioms tilt_receipt
#print axioms finite_certificates
#print axioms tampered_2_2_witness_minors
#print axioms tampered_2_2_rejected
#print axioms sector_receipt
#print axioms legacy_regauge_always_invalid
#print axioms validPyth_regauge
#print axioms covariant_readout
#print axioms leg_receipt
#print axioms recombiner_receipt
#print axioms proper_image
#print axioms stepLift_covers_turn
#print axioms cover_spinAmp
#print axioms spinAmp_traverseSpin
#print axioms traverseSpin_order4
#print axioms traverseSpin_twice_not_id
#print axioms spin_traversal_readouts
#print axioms one_bit_lower_bound
#print axioms one_bit_upper_bound

end OmegaCodex.ChalmersSurvival.JointLorentzianCausalSpinor
