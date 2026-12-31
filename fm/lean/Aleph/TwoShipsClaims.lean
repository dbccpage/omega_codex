/-!
# Two ships: finite owners for claims A-01–A-29, OP-3.5, OP-06–OP-10 and S6

Core Lean only, integers only. Every fraction is cleared and the scale is stated.
Paper: `atlas/ANA-200-SR-GR/paper.md`. Rust twin: `atlas/ANA-200-SR-GR/code/rust`,
module `ship_claims`. These claims once cited a module `Paper012Claims.lean` that is
not in the repository. This file replaces it and also covers claims that were only
prose.

Claims whose general owner already exists are cited in the ledger, not repeated here:
walk sums under origin shifts (`Aleph.RelayGauge`), recoverability by fibres and the
zero-diagonal residual (`Aleph.FiberDescent`), closed against exact
(`Aleph.CyclePeriod`), the layer-cake lift (`Aleph.LayerCakeLift`).

Limits of standard analysis that stay outside this file: Hölder's embedding theorem,
smooth reconstruction of a metric, EPS, de Rham theory, Einstein's equations.
AuthorityEffect: None.
-/

namespace Aleph.TwoShipsClaims

macro "poly_omega" : tactic => `(tactic| ((try simp only [Int.add_mul, Int.mul_add,
  Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm,
  Int.mul_left_comm, Int.neg_mul, Int.mul_neg, Int.neg_neg] at *) <;> omega))

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-! ## A-01: echoes and local order -/

theorem echo_bounds {E : Type} (before : E → E → Prop)
    (trans : ∀ a b c, before a b → before b c → before a c) (irrefl : ∀ a, ¬ before a a)
    {sent met back : E} (out : before sent met) (home : before met back) :
    before sent back ∧ sent ≠ back :=
  ⟨trans _ _ _ out home, fun h => irrefl met (trans _ _ _ (h ▸ home) out)⟩

/-- Two clocks with the same order of rows and different durations. -/
theorem order_does_not_fix_durations :
    ∃ f g : Nat → Nat, (∀ i j, i < j ↔ f i < f j) ∧ (∀ i j, i < j ↔ g i < g j) ∧
      f 1 - f 0 = g 1 - g 0 ∧ f 2 - f 1 ≠ g 2 - g 1 :=
  ⟨fun i => i, fun i => i * i, fun _ _ => Iff.rfl,
    fun _ _ => Nat.mul_self_lt_mul_self_iff.symm, by decide, by decide⟩

/-! ## A-02: what the repetition terms are for -/

abbrev Lex := Int × Int
def lexLt (p q : Lex) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- `σ = (0,1)` repeated any number of times stays below `P = (1,0)`. -/
theorem repeats_never_reach (k : Nat) (m n : Int) : lexLt (m, n + k) (m + 1, n) :=
  Or.inl (by show m < m + 1; omega)

/-- No order-preserving mark exists in any target where the repeats of `σ` outrun
every value, as they do in the reals. -/
theorem no_archimedean_mark {T : Type} (lt : T → T → Prop) (mark : Lex → T)
    (mono : ∀ p q, lexLt p q → lt (mark p) (mark q))
    (outrun : ∀ y, ∃ k : Nat, ¬ lt (mark (0, (k : Int))) y) : False := by
  have ⟨k, hk⟩ := outrun (mark (1, 0))
  exact hk (mono _ _ (Or.inl (by show (0 : Int) < 1; omega)))

def twoWay (p : Bool × Int) : Bool × Int := (p.1, if p.1 then p.2 - 1 else p.2 + 1)

/-- No fixed point is weaker than uniform displacement: this map moves one copy up and
the other down. -/
theorem free_but_not_uniform :
    (∀ p, twoWay p ≠ p) ∧ (∀ s m n, m < n → (twoWay (s, m)).2 < (twoWay (s, n)).2) ∧
      (twoWay (false, 0)).2 > 0 ∧ (twoWay (true, 0)).2 < 0 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro ⟨s, n⟩ h
    have := congrArg Prod.snd h
    cases s <;> simp only [twoWay, Bool.false_eq_true, ite_true, ite_false] at this <;> omega
  · intro s m n h
    cases s <;> simp only [twoWay, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-! ## A-03: the echo product -/

/-- `K = (Δb/Δa)(Δa'/Δb)` after unit changes `l, m`, cross-multiplied. -/
theorem echo_product_unit_free (a b a' l m : Int) :
    ((m * b) * (l * a')) * (a * b) = (b * a') * ((l * a) * (m * b)) := by
  simp only [Int.mul_comm, Int.mul_left_comm]

/-- `k_AC = k_AB k_BC` along an actual relay, cross-multiplied. -/
theorem relay_multiplies (a b c : Int) : c * (a * b) = (b * c) * a := by
  simp only [Int.mul_comm, Int.mul_left_comm]

/-! ## A-04, OP-06, S6-04: stationary records -/

/-- Shift `b_ij ↦ b_ij + a_j(u_j − u_i)`. With `2a_i a_j` cleared, the symmetric part is
fixed and the antisymmetric part moves by a difference of vertex values. -/
theorem normalized_origin_shift (ai aj ui uj bij bji : Int) :
    (bij + aj * (uj - ui)) * ai + (bji + ai * (ui - uj)) * aj = bij * ai + bji * aj ∧
    (bij + aj * (uj - ui)) * ai - (bji + ai * (ui - uj)) * aj =
      bij * ai - bji * aj + 2 * ((ai * aj) * (uj - ui)) := by
  have h : (bij + aj * (uj - ui)) * ai - (bji + ai * (ui - uj)) * aj =
      bij * ai - bji * aj + ((ai * aj) * (uj - ui) + (ai * aj) * (uj - ui)) := by poly_omega
  constructor
  · poly_omega
  · omega

/-- The shift `b_ij + a_j h_j − a_i h_i` changes the symmetric part when `a_i ≠ a_j`. -/
theorem unnormalized_shift_breaks :
    ∃ ai aj hi hj bij bji : Int,
      (bij + (aj * hj - ai * hi)) * ai + (bji + (ai * hi - aj * hj)) * aj ≠
        bij * ai + bji * aj := ⟨1, 2, 1, 0, 0, 0, by decide⟩

theorem cycleSum3_gauge_invariant (w12 w23 w31 u1 u2 u3 : Int) :
    (w12 + u2 - u1) + (w23 + u3 - u2) + (w31 + u1 - u3) = w12 + w23 + w31 := by omega
theorem cycleSum4_gauge_invariant (w12 w23 w34 w41 u1 u2 u3 u4 : Int) :
    (w12 + u2 - u1) + (w23 + u3 - u2) + (w34 + u4 - u3) + (w41 + u1 - u4) =
      w12 + w23 + w34 + w41 := by omega

/-- `F_ij(a_i t) = a_j(t + d_ij)`: the round trip reads `2S_ij` only. -/
theorem round_trip_reads_symmetric (ai t dij dji : Int) :
    ai * ((t + dij) + dji) = ai * t + ai * (dij + dji) := by poly_omega

/-- EXP-04, `S = 3, 4, 5`: relay dominance in all six directions is `|Ω| ≤ 2`. -/
theorem exp04_relay_bound (o : Int) :
    (0 ≤ 3 + 5 - 4 + o ∧ 0 ≤ 3 + 5 - 4 - o ∧ 0 ≤ 3 + 4 - 5 + o ∧ 0 ≤ 3 + 4 - 5 - o ∧
      0 ≤ 4 + 5 - 3 + o ∧ 0 ≤ 4 + 5 - 3 - o) ↔ (-2 ≤ o ∧ o ≤ 2) := by
  constructor
  · intro ⟨_, _, _, _, _, _⟩
    constructor <;> omega
  · intro ⟨_, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Widths `x ≥ 1/4`, `y ≥ 1/3`, `z ≤ 2/3` violate `z ≥ 3x/2 + y`. Scale 24. -/
theorem op06_relay_dominance_gap :
    (16 : Int) - (9 + 8) = -1 ∧
    ∀ x y z : Int, 6 ≤ x → 8 ≤ y → z ≤ 16 → 3 * x + 2 * y ≤ 2 * z → False :=
  ⟨by decide, fun x y z _ _ _ _ => by omega⟩

/-! ## A-05: the quadratic lift -/

/-- `2B_ij = q_oi + q_oj − q_ij` recovers `q_ij = B_ii + B_jj − 2B_ij`. -/
theorem lift_inverse (qoi qoj qij : Int) :
    (qoi + qoi - 0) + (qoj + qoj - 0) - 2 * (qoi + qoj - qij) = 2 * qij := by omega

theorem det_factorization (a b c : Int) :
    4 * ((a * a) * (b * b)) - (a * a + b * b - c * c) * (a * a + b * b - c * c) =
      ((a + b + c) * (a + b - c)) * ((a + c - b) * (b + c - a)) := by
  have h : (a * a) * (b * b) + (a * a) * (b * b) + (a * a) * (b * b) + (a * a) * (b * b) =
      (a * a + b * b - c * c) * (a * a + b * b - c * c) +
      ((a + b + c) * (a + b - c)) * ((a + c - b) * (b + c - a)) := by poly_omega
  omega

theorem det_positive {a b c : Int} (h1 : c < a + b) (h2 : b < a + c) (h3 : a < b + c) :
    0 < ((a + b + c) * (a + b - c)) * ((a + c - b) * (b + c - a)) :=
  Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega))
theorem det_negative {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < c) :
    ((a + b + c) * (a + b - c)) * ((a + c - b) * (b + c - a)) < 0 :=
  Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_pos_of_neg (by omega) (by omega))
    (Int.mul_pos (by omega) (by omega))
theorem det_zero (a b : Int) :
    ((a + b + (a + b)) * (a + b - (a + b))) * ((a + (a + b) - b) * (b + (a + b) - a)) = 0 := by
  rw [Int.sub_self, Int.mul_zero, Int.zero_mul]

/-! ## A-06: the five-ship record, computed from its distances -/

/-- Squared comparisons of CM-P-03, ships `1..5` as `0..4`. -/
def sq5 : Nat → Nat → Int
  | 0, 1 => 9 | 0, 2 => 16 | 1, 2 => 25 | 0, 3 => 25 | 1, 3 => 16 | 2, 3 => 9
  | 0, 4 => 25 | 1, 4 => 16 | 2, 4 => 73 | 3, 4 => 62
  | _, _ => 0
def q5 (i j : Nat) : Int := if i ≤ j then sq5 i j else sq5 j i
def twoB5 (i j : Nat) : Int := q5 0 i + q5 0 j - q5 i j
/-- `144·(joint Schur residual)·2` of ships `i, j` against ships `2, 3`. -/
def residual5 (i j : Nat) : Int :=
  144 * twoB5 i j - (8 * (twoB5 1 i * twoB5 1 j) + (9 * (twoB5 2 i * twoB5 2 j)) / 2)

/-- The retained table is `diag(9,16)`; each residual is `0`, the cross residual is
`1`, the block determinant is `−1`, and joint redundancy would need `d₄₅² = 64`. -/
theorem cm_p03_five_ship :
    (twoB5 1 1, twoB5 1 2, twoB5 2 2) = (18, 0, 32) ∧
    residual5 3 3 = 0 ∧ residual5 4 4 = 0 ∧ residual5 3 4 = 288 * 1 ∧
    (0 * 0 - 1 * 1 : Int) = -1 ∧ q5 0 3 + q5 0 4 - 2 * (81 / 9 - 256 / 16) = 64 := by decide

/-! ## A-08: an unforced flyby with a nonaffine comparison -/

/-- `p.1 + p.2 √2`. -/
abbrev Rt2 := Int × Int
def rmul (p q : Rt2) : Rt2 := (p.1 * q.1 + 2 * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

/-- `v = 3/5, b = 3`: the readings `−5+3√2, 3, 5+3√2` satisfy
`(F − γτ)² = γ²v²τ² + b²`, and their second difference is `−6 + 6√2`. -/
theorem flyby_is_not_affine :
    rmul (0, 3) (0, 3) = (3 * 3 + 3 * 3, 0) ∧ rmul (3, 0) (3, 0) = (0 * 0 + 3 * 3, 0) ∧
    ((5 : Int) - 2 * 3 + (-5), (3 : Int) + 3) = (-6, 6) ∧ (6 * 6 : Int) ≠ 2 * (6 * 6) := by
  decide

/-! ## A-09: the quadratic delay law -/

theorem quadratic_third_difference (a b c m h : Int) :
    (a * ((m + 3 * h) * (m + 3 * h)) + b * (m + 3 * h) + c)
      - 3 * (a * ((m + 2 * h) * (m + 2 * h)) + b * (m + 2 * h) + c)
      + 3 * (a * ((m + h) * (m + h)) + b * (m + h) + c) - (a * (m * m) + b * m + c) = 0 := by
  have e2 : m + 2 * h = m + h + h := by omega
  have e3 : m + 3 * h = m + h + h + h := by omega
  have h1 (k : Int) : 3 * k = k + k + k := by omega
  rw [e2, e3, h1, h1]; poly_omega

theorem cancel {x y : Int} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h
  · exact absurd h hx
  · exact h

/-- Readings at three distinct times fix the coefficients. -/
theorem three_samples_fix_quadratic (a b c x y z : Int) (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (h1 : a * (x * x) + b * x + c = 0) (h2 : a * (y * y) + b * y + c = 0)
    (h3 : a * (z * z) + b * z + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : (x - y) * (a * (x + y) + b) = 0 := by poly_omega
  have e2 : (y - z) * (a * (y + z) + b) = 0 := by poly_omega
  have f1 := cancel (by omega) e1
  have f2 := cancel (by omega) e2
  have e3 : (x - z) * a = 0 := by poly_omega
  have ha := cancel (by omega) e3
  subst ha
  have hb : b = 0 := by omega
  subst hb
  exact ⟨rfl, rfl, by omega⟩

/-- `Q(m) = 1 + 4m²` passes the third difference and needs speed `2`. -/
theorem superluminal_record_refused (p q : Int) (hq : 0 < q) (slow : p * p < q * q) :
    p * p ≠ 4 * (q * q) := by
  have := Int.mul_pos hq hq
  omega

/-! ## A-10: the stationary-point identity, by contact order

`G = γ²`. The derivative at a point is the slope of the line that meets the curve
there twice. -/

/-- The delay curve `(F − γe)² = (γ²−1)e² + b²`, times `γ²`, on the line
`F = (e + b)/γ`: the defect is `(1 − γ²)(e + b)²`, a double root at the paired emission
`e = −b`. So `F'(e*) = 1/γ`. -/
theorem paired_emission_contact (G e b : Int) :
    ((e + b) - G * e) * ((e + b) - G * e) - (G * (G - 1)) * (e * e) - G * (b * b) =
      (1 - G) * ((e + b) * (e + b)) := by poly_omega

/-- `L²/4 = b² + w m²` against `L/2 = b + w m²/(2b)`: fourth-order contact at `m = 0`, so
`L(t*) L''(t*) = 4w`, with `w = v²`. -/
theorem midpoint_contact (w b m : Int) :
    (2 * (b * b) + w * (m * m)) * (2 * (b * b) + w * (m * m)) -
      4 * ((b * b) * (b * b + w * (m * m))) = (w * w) * ((m * m) * (m * m)) := by
  have e : 2 * (b * b) = b * b + b * b := by omega
  have f (k : Int) : 4 * k = k + k + k + k := by omega
  rw [e, f]; poly_omega

/-- `v = 3/5, γ = 5/4`: the paired emission balances, the midpoint does not. Scale
`400`. -/
theorem stationary_point_values :
    (4 * 9 * 16 : Int) = 4 * (400 - 256) ∧ (4 * 9 * 16 : Int) ≠ 4 * (400 - 625) := by decide

/-! ## A-11: the transformation family -/

/-- Unnormalized map `(x, t) ↦ (x − v t, t − κ v x)`. -/
def move (k v : Int) (p : Int × Int) : Int × Int := (p.1 - v * p.2, p.2 - k * (v * p.1))

/-- Two moves compose to one with velocity `(u + v)/(1 + κuv)`, up to that factor. -/
theorem moves_compose (k u v x t : Int) :
    move k v (move k u (x, t)) =
      ((1 + k * (u * v)) * x - (u + v) * t, (1 + k * (u * v)) * t - k * ((u + v) * x)) := by
  apply Prod.ext <;> simp only [move] <;> poly_omega

/-- `t² − κx²` is kept up to `1 − κv²`. `κ = 0` keeps `t`; `κ = 1/c²` is Lorentz. -/
theorem move_keeps_form (k v x t : Int) :
    (move k v (x, t)).2 * (move k v (x, t)).2 -
        k * ((move k v (x, t)).1 * (move k v (x, t)).1) =
      (1 - k * (v * v)) * (t * t - k * (x * x)) := by
  simp only [move]; poly_omega

/-- `x ↦ x/(1+x)` keeps lines and not midpoints: `0, 1, 2 ↦ 0, 1/2, 2/3`. -/
theorem lines_do_not_force_affine : (2 : Int) * (1 * 3) ≠ 0 + 2 * 2 := by decide

/-! ## A-12: the invariant forgets the record -/

theorem boost_keeps_product (p q l m : Int) : (l * p) * (m * q) = (l * m) * (p * q) := by
  simp only [Int.mul_comm, Int.mul_left_comm]
theorem same_interval_different_record :
    (4 * 4 - 0 * 0 : Int) = 5 * 5 - 3 * 3 ∧ ((4 + 0 : Int), (4 - 0 : Int)) ≠ (5 + 3, 5 - 3) := by
  decide

/-! ## A-13: endpoint factors do not fix totals -/

def total : List Int → Int
  | [] => 0
  | r :: l => r + total l
/-- Any discrepancy `d` occurs between histories with the same first and last rate. -/
theorem endpoints_do_not_fix_total (first last d : Int) :
    ∃ l m : List Int, l.head? = some first ∧ m.head? = some first ∧ l.getLast? = some last ∧
      m.getLast? = some last ∧ total m - total l = d :=
  ⟨[first, 0, last], [first, d, last], rfl, rfl, rfl, rfl, by simp only [total]; omega⟩

/-! ## A-14, A-18: the null cone fixes the form up to scale -/

/-- Symmetric form on `(t, x, y, z)`. -/
structure Form where
  (tt tx ty tz xx yy zz xy xz yz : Int)
def Form.at (g : Form) (t x y z : Int) : Int :=
  g.tt * (t * t) + g.xx * (x * x) + g.yy * (y * y) + g.zz * (z * z) +
    2 * (g.tx * (t * x) + g.ty * (t * y) + g.tz * (t * z) + g.xy * (x * y) + g.xz * (x * z) +
      g.yz * (y * z))

/-- Nine light rays are enough: six along the axes and three `3-4-5` rays. The form is
then `tt·(t² − x² − y² − z²)`. -/
theorem null_rays_fix_form_up_to_scale (g : Form)
    (px : g.at 1 1 0 0 = 0) (nx : g.at 1 (-1) 0 0 = 0) (py : g.at 1 0 1 0 = 0)
    (ny : g.at 1 0 (-1) 0 = 0) (pz : g.at 1 0 0 1 = 0) (nz : g.at 1 0 0 (-1) = 0)
    (hxy : g.at 5 3 4 0 = 0) (hxz : g.at 5 3 0 4 = 0) (hyz : g.at 5 0 3 4 = 0) :
    ∀ t x y z, g.at t x y z = g.tt * (t * t - x * x - y * y - z * z) := by
  simp only [Form.at] at *
  have h1 : g.tx = 0 := by omega
  have h2 : g.ty = 0 := by omega
  have h3 : g.tz = 0 := by omega
  have h4 : g.xx = -g.tt := by omega
  have h5 : g.yy = -g.tt := by omega
  have h6 : g.zz = -g.tt := by omega
  have h7 : g.xy = 0 := by omega
  have h8 : g.xz = 0 := by omega
  have h9 : g.yz = 0 := by omega
  intro t x y z
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [Int.zero_mul, Int.mul_sub, Int.neg_mul]; omega

/-- One clock reading fixes the scale that light leaves free. -/
theorem one_clock_fixes_scale (g h : Form) (same : g.at 1 0 0 0 = h.at 1 0 0 0) :
    g.tt = h.tt := by simp only [Form.at] at same; omega

/-! ## A-15: accelerated ships in flat space

Null coordinates `u = x + t`, `v = x − t`. A ship at Rindler position `r` sits at
`(r e, r / e)`; `e` is its boost factor. -/

/-- Light out keeps `v`, light back keeps `u`. The round trip multiplies the boost by
`(r₂/r₁)²`, whatever the start: a stationary record. -/
theorem rindler_round_trip (r1 r2 e1 e2 e3 : Int) (out : r1 * e2 = r2 * e1)
    (back : r1 * e3 = r2 * e2) : (r1 * r1) * e3 = (r2 * r2) * e1 := by
  calc (r1 * r1) * e3 = r1 * (r1 * e3) := Int.mul_assoc ..
    _ = r2 * (r1 * e2) := by rw [back]; simp only [Int.mul_left_comm]
    _ = (r2 * r2) * e1 := by rw [out, Int.mul_assoc]

/-- Positions `1, 2, 4`: equal optical steps, ruler steps `1` and `2`. -/
theorem optical_is_not_ruler : (2 * 2 : Int) = 1 * 4 ∧ (2 - 1 : Int) ≠ 4 - 2 := by decide

/-! ## A-16: a finite test that rejects flat inertial motion -/

theorem affine_sq_second_diff (a1 a2 a3 v1 v2 v3 : Int) :
    let q := fun t : Int => (a1 + v1 * t) * (a1 + v1 * t) + (a2 + v2 * t) * (a2 + v2 * t) +
      (a3 + v3 * t) * (a3 + v3 * t)
    q 2 - 2 * q 1 + q 0 = 2 * (v1 * v1 + v2 * v2 + v3 * v3) := by
  have h (a v : Int) : (a + v * 2) * (a + v * 2) - 2 * ((a + v * 1) * (a + v * 1)) +
      (a + v * 0) * (a + v * 0) = 2 * (v * v) := by
    have e : v * 2 = v + v := by omega
    have f (k : Int) : 2 * k = k + k := by omega
    rw [e, Int.mul_one, Int.mul_zero, Int.add_zero, f, f]; poly_omega
  have h1 := h a1 v1
  have h2 := h a2 v2
  have h3 := h a3 v3
  simp only
  omega

/-- `(4, 4, 1)` has second difference `−3`, so no straight flat motion gives it. -/
theorem exp09_record_refused :
    ¬ ∃ a1 a2 a3 v1 v2 v3 : Int, ∀ t q : Int, (t, q) ∈ [((0 : Int), (4 : Int)), (1, 4), (2, 1)] →
      (a1 + v1 * t) * (a1 + v1 * t) + (a2 + v2 * t) * (a2 + v2 * t) +
        (a3 + v3 * t) * (a3 + v3 * t) = q := by
  intro ⟨a1, a2, a3, v1, v2, v3, h⟩
  have h0 := h 0 4 (.head _)
  have h1 := h 1 4 (.tail _ (.head _))
  have h2 := h 2 1 (.tail _ (.tail _ (.head _)))
  have hd := affine_sq_second_diff a1 a2 a3 v1 v2 v3
  simp only at hd
  have := sq_nonneg v1
  have := sq_nonneg v2
  have := sq_nonneg v3
  omega

/-! ## A-17: routes and loops -/

theorem route_is_loop {X Y : Type} (f g : X → Y) (back : Y → X) (l : ∀ x, back (g x) = x)
    (r : ∀ y, g (back y) = y) : (∀ x, f x = g x) ↔ ∀ x, back (f x) = x :=
  ⟨fun h x => by rw [h, l], fun h x => by rw [← r (f x), h]⟩

/-- Two reset routes disagree, and no loop correction `d` accounts for it. -/
theorem resets_have_no_loop : ¬ ∃ d : Bool → Bool, ∀ x, (fun _ => false) x = (fun _ => true) (d x) :=
  fun ⟨_, h⟩ => Bool.noConfusion (h true)

/-! ## A-20, A-21, A-24: Bell tables -/

def sgn (b : Bool) : Int := if b then -1 else 1
/-- Context-free assignment with a weight. -/
structure Row where
  (w : Int) (a0 a1 b0 b1 : Bool)
def Row.a (r : Row) (x : Bool) : Bool := if x then r.a1 else r.a0
def Row.b (r : Row) (y : Bool) : Bool := if y then r.b1 else r.b0
def Row.s (r : Row) : Int :=
  sgn r.a0 * (sgn r.b0 + sgn r.b1) + sgn r.a1 * (sgn r.b0 - sgn r.b1)

theorem chsh_det_bound (r : Row) : r.s = 2 ∨ r.s = -2 := by
  obtain ⟨w, a0, a1, b0, b1⟩ := r
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    simp only [Row.s, sgn, Bool.false_eq_true, ite_true, ite_false] <;> omega

def mass : List Row → Int
  | [] => 0
  | r :: l => r.w + mass l
def negMass : List Row → Int
  | [] => 0
  | r :: l => (if r.w < 0 then -r.w else 0) + negMass l
def corr (x y : Bool) : List Row → Int
  | [] => 0
  | r :: l => r.w * (sgn (r.a x) * sgn (r.b y)) + corr x y l
def score (l : List Row) : Int :=
  corr false false l + corr false true l + corr true false l - corr true true l

theorem score_cons (r : Row) (l : List Row) : score (r :: l) = r.w * r.s + score l := by
  simp only [score, corr, Row.a, Row.b, Row.s, Bool.false_eq_true, ite_true, ite_false,
    Int.mul_add, Int.mul_sub]
  omega

/-- `|S| ≤ 2 + 4N`: the price of a signed global table is negative mass. -/
theorem negative_mass_bound (l : List Row) :
    score l ≤ 2 * mass l + 4 * negMass l ∧ -(score l) ≤ 2 * mass l + 4 * negMass l := by
  induction l with
  | nil => decide
  | cons r l ih =>
    rw [score_cons]
    simp only [mass, negMass]
    obtain ⟨i1, i2⟩ := ih
    rcases chsh_det_bound r with h | h <;> rw [h] <;> split <;> constructor <;> omega

theorem no_negative_mass (l : List Row) (h : ∀ r ∈ l, 0 ≤ r.w) : negMass l = 0 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have h1 := h r (List.mem_cons_self ..)
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [negMass, h2]
    split <;> omega

/-- Every nonnegative mixture: `|S| ≤ 2`. -/
theorem positive_joint_bound (l : List Row) (h : ∀ r ∈ l, 0 ≤ r.w) :
    score l ≤ 2 * mass l ∧ -(score l) ≤ 2 * mass l := by
  have := negative_mass_bound l
  rw [no_negative_mass l h] at this
  obtain ⟨h1, h2⟩ := this
  constructor <;> omega

/-- Weights that are squares of a common table are still nonnegative weights. -/
theorem squared_amplitudes_do_not_help (l : List Row) (h : ∀ r ∈ l, ∃ z : Int, r.w = z * z) :
    score l ≤ 2 * mass l :=
  (positive_joint_bound l fun r hr => by
    have ⟨z, hz⟩ := h r hr
    rw [hz]; exact sq_nonneg z).1

/-- The wins of the PR rule `a ⊕ b = x ∧ y` on one assignment. -/
def wins (a0 a1 b0 b1 : Bool) : Nat :=
  (if xor a0 b0 = false then 1 else 0) + (if xor a0 b1 = false then 1 else 0) +
    (if xor a1 b0 = false then 1 else 0) + (if xor a1 b1 = true then 1 else 0)
/-- `S = p/q`: weights `(S+2)/32` on three wins and `(2−S)/32` on one, times `32q`. -/
def signedWeight (p q : Int) (a0 a1 b0 b1 : Bool) : Int :=
  if wins a0 a1 b0 b1 = 3 then p + 2 * q else 2 * q - p
def bools : List Bool := [false, true]
def signedTable (p q : Int) : List Row :=
  bools.flatMap fun a0 => bools.flatMap fun a1 => bools.flatMap fun b0 =>
    bools.map fun b1 => ⟨signedWeight p q a0 a1 b0 b1, a0, a1, b0, b1⟩

/-- Every assignment wins one or three rows. -/
theorem wins_one_or_three (a0 a1 b0 b1 : Bool) :
    wins a0 a1 b0 b1 = 1 ∨ wins a0 a1 b0 b1 = 3 := by
  revert a0 a1 b0 b1; decide

macro "table_simp" : tactic => `(tactic| simp only [signedTable, bools, List.flatMap_cons,
  List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
  List.nil_append, mass, corr, signedWeight, wins, Row.a, Row.b, sgn, Bool.xor_false,
  Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
  ite_true, ite_false, Nat.reduceAdd, Nat.reduceEqDiff, Int.mul_one, Int.one_mul, Int.mul_neg,
  Int.neg_mul, Int.neg_neg, Int.add_zero])

/-- The signed table is normalized and reproduces `E = η, η, η, −η`, `η = S/4`. -/
theorem signed_table_exact (p q : Int) :
    mass (signedTable p q) = 32 * q ∧ corr false false (signedTable p q) = 8 * p ∧
    corr false true (signedTable p q) = 8 * p ∧ corr true false (signedTable p q) = 8 * p ∧
    corr true true (signedTable p q) = -(8 * p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> table_simp <;> omega

/-- It has the least negative mass: `N = (S − 2)/4`, for `S = 4, 3, 12/5`. -/
theorem signed_table_values :
    (negMass (signedTable 4 1), (32 * 1 : Int)) = (16, 32) ∧
    (negMass (signedTable 3 1), (32 * 1 : Int)) = (8, 32) ∧
    (negMass (signedTable 12 5), (32 * 5 : Int)) = (16, 160) ∧
    signedWeight 4 1 false false false false = 6 ∧ signedWeight 4 1 false true false false = 6 ∧
    signedWeight 4 1 false true false true = -2 := by decide
theorem signed_table_optimal (l : List Row) (p q : Int) (hm : mass l = 32 * q)
    (hs : score l = 32 * p) : 8 * (p - 2 * q) ≤ negMass l := by
  have := (negative_mass_bound l).1
  omega

/-! ## OP-3.5: the PR box -/

/-- Twice the PR table. -/
def prBox (x y a b : Bool) : Int := if xor a b = (x && y) then 1 else 0
theorem prBox_norm (x y : Bool) :
    prBox x y false false + prBox x y false true + prBox x y true false + prBox x y true true
      = 2 := by revert x y; decide
theorem prBox_no_signaling_alice (x a y y' : Bool) :
    prBox x y a false + prBox x y a true = prBox x y' a false + prBox x y' a true := by
  revert x a y y'; decide
theorem prBox_no_signaling_bob (y b x x' : Bool) :
    prBox x y false b + prBox x y true b = prBox x' y false b + prBox x' y true b := by
  revert y b x x'; decide
def prCorr (x y : Bool) : Int :=
  prBox x y false false + prBox x y true true - prBox x y false true - prBox x y true false
/-- `S = 4`, and `4² > (2√2)²`. -/
theorem prBox_beyond_quantum :
    prCorr false false + prCorr false true + prCorr true false - prCorr true true = 2 * 4 ∧
      (4 * 4 : Int) > 8 := by decide

/-! ## A-22, A-25, A-26: squares, signs and phases -/

theorem hellinger (l : List (Int × Int)) :
    total (l.map fun p => (p.1 - p.2) * (p.1 - p.2)) + 2 * total (l.map fun p => p.1 * p.2) =
      total (l.map fun p => p.1 * p.1) + total (l.map fun p => p.2 * p.2) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h : (p.1 - p.2) * (p.1 - p.2) + 2 * (p.1 * p.2) = p.1 * p.1 + p.2 * p.2 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm p.2 p.1]; omega
    simp only [List.map_cons, total]
    omega

/-- The nonnegative root is unique, the sign is lost. -/
theorem root_unique {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) : a = b := by
  rcases Int.lt_trichotomy a b with hl | he | hg
  · have := Int.mul_self_lt_mul_self ha hl; omega
  · exact he
  · have := Int.mul_self_lt_mul_self hb hg; omega
theorem sign_is_lost (a : Int) : (-a) * (-a) = a * a := Int.neg_mul_neg a a

theorem weights_cannot_cancel {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by constructor <;> omega
/-- A plane amplitude gives `1 ± cos φ`, with `(c, s)` on the circle of radius `n`. -/
theorem plane_interference (n c s : Int) (h : c * c + s * s = n * n) :
    (n + c) * (n + c) + s * s = 2 * (n * (n + c)) ∧
      (n - c) * (n - c) + s * s = 2 * (n * (n - c)) := by
  constructor <;> simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_comm c n] <;> omega
/-- One reading leaves `±φ`; a second reading separates them. -/
theorem second_reading_needed :
    (5 + 3 : Int) = 5 + 3 ∧ (3 * 3 + 4 * 4 : Int) = 3 * 3 + (-4) * (-4) ∧
      (5 - 4 : Int) ≠ 5 - (-4) := by decide

/-- `x⁴` fails the parallelogram law. -/
theorem fourth_power_fails : ((1 + 1) ^ 4 + (1 - 1) ^ 4 : Int) ≠ 2 * 1 ^ 4 + 2 * 1 ^ 4 := by decide
/-- An additive map that keeps the squared weight keeps the polar form. -/
theorem weight_keeps_polar {V : Type} (add : V → V → V) (N : V → Int) (U : V → V)
    (hU : ∀ x y, U (add x y) = add (U x) (U y)) (hN : ∀ x, N (U x) = N x) (x y : V) :
    N (add (U x) (U y)) - N (U x) - N (U y) = N (add x y) - N x - N y := by
  rw [← hU, hN, hN, hN]

/-- A bilinear table on two bits each is fixed by four product rows. -/
theorem products_fix_bilinear (f : Int × Int → Int × Int → Int)
    (l : ∀ a b y, f (a, b) y = a * f (1, 0) y + b * f (0, 1) y)
    (r : ∀ x a b, f x (a, b) = a * f x (1, 0) + b * f x (0, 1)) (a b c d : Int) :
    f (a, b) (c, d) = a * (c * f (1, 0) (1, 0) + d * f (1, 0) (0, 1)) +
      b * (c * f (0, 1) (1, 0) + d * f (0, 1) (0, 1)) := by
  rw [l, r (1, 0), r (0, 1)]

/-! ### OP-08: real states that local tests cannot tell apart

`Y⊗Y = −K⊗K` with `K = ((0,−1),(1,0))` real. States are scaled by `4`. -/

abbrev M2 := Bool → Bool → Int
def one2 : M2 := fun i j => if i = j then 1 else 0
def K : M2 := fun i j => if i = j then 0 else if i then 1 else -1
def symm (p q r : Int) : M2 := fun i j => if i = j then (if i then r else p) else q
def rho0 (i j k l : Bool) : Int := one2 i k * one2 j l
def rho1 (i j k l : Bool) : Int := one2 i k * one2 j l - K i k * K j l
def sumB (f : Bool → Int) : Int := f false + f true
/-- `Tr[ρ (E⊗F)]`. -/
def test (rho : Bool → Bool → Bool → Bool → Int) (E F : M2) : Int :=
  sumB fun i => sumB fun j => sumB fun k => sumB fun l => rho i j k l * (E k i * F l j)

/-- Every pair of real symmetric local tests gives the same number on both states. -/
theorem op08_real_local_tests_blind (p q r p' q' r' : Int) :
    test rho1 (symm p q r) (symm p' q' r') = test rho0 (symm p q r) (symm p' q' r') := by
  simp only [test, sumB, rho0, rho1, one2, K, symm, Bool.false_eq_true, Bool.true_eq_false,
    ite_true, ite_false, Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, Int.mul_neg,
    Int.neg_mul, Int.neg_neg, Int.sub_zero, Int.zero_sub]
  omega
/-- The joint `Y⊗Y` reading separates them: `0` against `4`, that is `0` against `1`. -/
theorem op08_joint_test_separates :
    test rho0 K K = 0 ∧ -(test rho1 K K) = 4 := by decide
/-- `ρ₁` is a state: its form is a sum of squares. -/
theorem op08_rho1_positive (a b c d : Int) :
    let v : Bool → Bool → Int := fun i j => if i then (if j then d else c) else (if j then b else a)
    (sumB fun i => sumB fun j => sumB fun k => sumB fun l => v i j * (rho1 i j k l * v k l)) =
      (a - d) * (a - d) + (b + c) * (b + c) := by
  simp only [sumB, rho1, one2, K, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul,
    Int.neg_neg, Int.sub_zero, Int.zero_sub]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm d a,
    Int.mul_comm c b]
  omega

/-! ## A-27: aging and Bell failure are independent -/

/-- A nonnegative joint table of mass `4` with the given correlators. -/
def HasJoint (E : Bool → Bool → Int) : Prop :=
  ∃ l : List Row, (∀ r ∈ l, 0 ≤ r.w) ∧ mass l = 4 ∧ ∀ x y, corr x y l = E x y
def flat (_ _ : Bool) : Int := 0
def strong (x y : Bool) : Int := if x && y then -3 else 3
theorem flat_has_joint : HasJoint flat := by
  refine ⟨[⟨2, false, false, false, false⟩, ⟨2, false, false, true, true⟩], ?_, by decide,
    by decide⟩
  intro r hr
  rcases List.mem_cons.mp hr with h | hr
  · rw [h]; decide
  · rcases List.mem_cons.mp hr with h | hr
    · rw [h]; decide
    · cases hr
/-- `S = 3`. -/
theorem strong_has_none : ¬ HasJoint strong := by
  intro ⟨l, hw, hm, hc⟩
  have h := (positive_joint_bound l hw).1
  simp only [score, hc, hm] at h
  exact absurd h (by decide)
/-- All four combinations occur. -/
theorem aging_and_bell_independent (aged bell : Bool) :
    ∃ (home away : Int) (E : Bool → Bool → Int),
      (home ≠ away ↔ aged = true) ∧ (¬ HasJoint E ↔ bell = true) := by
  refine ⟨5, if aged then 4 else 5, if bell then strong else flat, ?_, ?_⟩
  · cases aged <;> decide
  · cases bell
    · exact ⟨fun h => absurd flat_has_joint h, fun h => nomatch h⟩
    · exact ⟨fun _ => rfl, fun _ => strong_has_none⟩

/-! ## A-28, A-29: a joint model -/

def foldAdd {W : Type} (add : W → W → W) (zero : W) : List W → W
  | [] => zero
  | f :: l => add f (foldAdd add zero l)
/-- If the joint value `p(E, F)` is additive in Bob's effect, and each of Bob's settings
sums to the same unit, Alice's marginal does not depend on his setting. The product form
`p(E, F)` is what microcausality supplies. -/
theorem commuting_ports_do_not_signal {V W : Type} (add : W → W → W) (zero unit : W)
    (p : V → W → Int) (p0 : ∀ e, p e zero = 0) (pa : ∀ e f g, p e (add f g) = p e f + p e g)
    (setting : Bool → List W) (full : ∀ y, foldAdd add zero (setting y) = unit) (e : V)
    (y : Bool) : total ((setting y).map (p e)) = p e unit := by
  have h : ∀ l, total (l.map (p e)) = p e (foldAdd add zero l) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, total, foldAdd, p0]
    | cons f l ih => simp only [List.map_cons, total, foldAdd, pa, ih]
  rw [h, full]

/-- EXP-16 tables from one quantum state. Bell weights `(22, 10, 4, 4)/40` on
`Φ⁺, Φ⁻, Ψ⁺, Ψ⁻` give `ZZ = 24/40`, `XX = 12/40`, hence rows `16, 4` and `13, 7`. -/
theorem exp16_tables_are_quantum :
    (22 + 10 + 4 + 4 : Int) = 40 ∧ (22 + 10 - 4 - 4 : Int) = 24 ∧
    (22 - 10 + 4 - 4 : Int) = 12 ∧ (4 * 16 : Int) = 40 + 24 ∧ (4 * 4 : Int) = 40 - 24 ∧
    (4 * 13 : Int) = 40 + 12 ∧ (4 * 7 : Int) = 40 - 12 ∧ (16 + 4 + 4 + 16 : Int) = 40 ∧
    (13 + 7 + 7 + 13 : Int) = 40 := by decide

/-! ## OP-07, S6-02 -/

/-- `v = 3/5, b = 3`, `(sin θ, cos θ) = (3/5, 4/5)`. Squared acceleration
`(v⁴/b²)(cos²θ + 1/sin²θ) = 769/15625`, cross-multiplied. -/
theorem op07_twirl_accelerates :
    ((81 : Int) * (16 * 9 + 25 * 25)) * 15625 = 769 * ((625 * 9) * (25 * 9)) := by decide
/-- Bearings `(0,5,0)` and `(3,0,4)`, scale `5`: same length, different direction. -/
theorem op07_bearing_distinguishes :
    (0 * 0 + 5 * 5 + 0 * 0 : Int) = 3 * 3 + 0 * 0 + 4 * 4 ∧
      ((0 : Int), (5 : Int), (0 : Int)) ≠ (3, 0, 4) := by decide
/-- `L(s) = (9s + 15√(s²+16))/8` at `s = ±3` is `102/8` and `48/8`: not a centred delay. -/
theorem stage6_cm4_asymmetry :
    (5 * 5 : Int) = 3 * 3 + 16 ∧ (9 * 3 + 15 * 5 : Int) = 102 ∧ (9 * (-3) + 15 * 5 : Int) = 48 := by
  decide

/-! ## OP-3.5, OP-09: phase laws -/

/-- A constant law cannot give `1` and `1/2`. -/
theorem op35_constant_phase_refused : ¬ ∃ p : Int, 2 * 1 = p ∧ 1 = p := by
  intro ⟨p, h1, h2⟩; omega
/-- `P(1) = 1/2` forces `cos δ = 0`; then `cos 2δ = −1` and `P(2) = 0`, not `1/2`. -/
theorem op35_linear_phase_refused (n c s : Int) (hn : 0 < n) (unit : c * c + s * s = n * n)
    (half : n + c = n) : n * n + (c * c - s * s) = 0 ∧ 2 * (n * n + (c * c - s * s)) ≠ 2 * (n * n) := by
  have hc : c = 0 := by omega
  subst hc
  have := Int.mul_pos hn hn
  constructor <;> omega

theorem phase_second_diff_shift (p1 p2 p3 u : Int) :
    (p1 + u) + (p3 + u) - 2 * (p2 + u) = p1 + p3 - 2 * p2 := by omega
theorem phase_second_diff_linear (p d k : Int) :
    (p + d * k) + (p + d * (k + 2)) - 2 * (p + d * (k + 1)) = 0 := by
  simp only [Int.mul_add]; omega
/-- Drift with steps at most `e` gives a residual of at most `2e`. -/
theorem op09_bounded_drift (d1 d2 d3 e : Int) (h1 : d2 - d1 ≤ e) (h2 : -e ≤ d2 - d1)
    (h3 : d3 - d2 ≤ e) (h4 : -e ≤ d3 - d2) :
    d1 + d3 - 2 * d2 ≤ 2 * e ∧ -(2 * e) ≤ d1 + d3 - 2 * d2 := by constructor <;> omega
theorem op09_free_drift_fits_anything (law seen : Nat → Int) :
    ∃ drift : Nat → Int, ∀ k, law k + drift k = seen k :=
  ⟨fun k => seen k - law k, fun k => by show law k + (seen k - law k) = seen k; omega⟩

/-! ## OP-10: one octant of a sphere

A great-circle quarter turn moves a tangent frame by a quarter rotation about the pole of
that circle. Go `x → y → z → x`. -/

abbrev V3 := Int × Int × Int
def rotX (v : V3) : V3 := (v.1, -v.2.2, v.2.1)
def rotY (v : V3) : V3 := (v.2.2, v.2.1, -v.1)
def rotZ (v : V3) : V3 := (-v.2.1, v.1, v.2.2)
/-- The traveller returns to `x` with its frame turned by a quarter about `x`. The octant
holds an eighth of the sphere, area `π/2`. -/
theorem octant_turns_frame (v : V3) : rotY (rotX (rotZ v)) = rotX v := by
  obtain ⟨a, b, c⟩ := v
  simp only [rotX, rotY, rotZ, Int.neg_neg]

structure Quat where
  (r i j k : Int)
deriving DecidableEq
def qmul (p q : Quat) : Quat :=
  ⟨p.r * q.r - p.i * q.i - p.j * q.j - p.k * q.k, p.r * q.i + p.i * q.r + p.j * q.k - p.k * q.j,
    p.r * q.j - p.i * q.k + p.j * q.r + p.k * q.i, p.r * q.k + p.i * q.j - p.j * q.i + p.k * q.r⟩
/-- The same loop for a half-integer spin, quarter turns written `1 + i, 1 + j, 1 + k`
(norm `2`). The result is `2(1 + i)`: angle `π/4`, half of the frame's. -/
theorem octant_phase : qmul (qmul ⟨1, 0, 1, 0⟩ ⟨1, 1, 0, 0⟩) ⟨1, 0, 0, 1⟩ = ⟨2, 2, 0, 0⟩ := by decide

/-- Joint loop record: where the `y` axis goes, and the phase in eighths of a turn. -/
abbrev LoopRecord := V3 × Int
def curved : LoopRecord := (rotY (rotX (rotZ (0, 1, 0))), 1)
def flatLoop (drift : Int) : LoopRecord := ((0, 1, 0), drift)
/-- No amount of channel drift turns the flat record into the curved one. -/
theorem op10_flat_with_drift_refused (drift : Int) : flatLoop drift ≠ curved :=
  fun h => absurd (congrArg Prod.fst h) (by decide : (flatLoop 0).1 ≠ curved.1)
/-- A flat model with free transport `Q` and drift gives the same record. -/
theorem op10_free_transport_fits : ∃ (Q : V3 → V3) (drift : Int), (Q (0, 1, 0), drift) = curved :=
  ⟨fun v => rotY (rotX (rotZ v)), 1, rfl⟩

end Aleph.TwoShipsClaims
