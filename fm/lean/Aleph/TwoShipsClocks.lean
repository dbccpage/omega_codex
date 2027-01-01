/-!
# Two gravitating clocks: the mixed phase and the reunion score

Finite exact companion of the Rust crate `atlas/ANA-200-SR-GR/code/rust/src/two_ships`
(claims TS-C-01–12 of `atlas/ANA-200-SR-GR/paper.md`). Two clocks each carry one energy bit. A joint phase acts
only when both bits are high.

* `mixed_reset`, `mixed_zero_iff`: the mixed difference of a 2×2 phase table is
  unchanged by row and column resets, and vanishes exactly when the table is a row
  part plus a column part. `mixed_reset_mod` is the same with phases read modulo a
  full turn.
* `source_probe_reciprocal`: both source–probe shifts equal the mixed difference.
* `mixed_of_quadratic_energy`: for an energy that is quadratic in the sources, the
  mixed difference is the cross term. Supports and self-energies drop out.
  `battery_beside_clock`: if one ship's total source is the same in both of its
  branches, the mixed difference is zero.
* `score_operator`: `√2·S = 2(−XZ + ZX)` as an operator identity for the analyzers
  bolted to the named ships.
* `xz_alice`, `zx_alice`, … : the correlators of the four-amplitude state, with the
  joint phase given as an integer point `(c, s)`, `c² + s² = n²`. Values are scaled
  by the state's norm `4n²`.
* `score_alice`, `score_bob`, `score_no_aging`, `score_quarter`: the score on each
  itinerary. `score_alice_pi`, `score_bob_pi`, `score_quarter_pi`: `√2·S = 4, −4, 2`,
  that is `S = 2√2, −2√2, √2`.
* `yz_alice`, `yz_no_aging`: the extra setting that reads the sign of the joint
  phase. The sign differs between the two itineraries.
* `visibility_concurrence`: local visibility² + concurrence² = 1 on the state.
  `visibility_score_link`: on the Alice itinerary the score is that concurrence².
* `product_bound`, `mixture_bound`: with these analyzers every product state, and
  every mixture of them, has `−XZ + ZX ≤ 1`, so `S ≤ √2`. `feedback_attains`: the
  measure-and-feedback rival reaches it.
* `couplings_fit_any_pair`: two free couplings fit any two readings.
  `shared_coupling_factorizes`: one shared coupling obeys `χ_AB χ_CD = χ_AC χ_BD`.
* `leak_multiplies_coherence`, `coherence_budget`: a leaked branch record multiplies each
  ship's coherence, and `S = √2(v_A + v_B)` at half a turn.
* `bus_is_joint_phase`: a fixed-background bus makes the same state.
* `partner_bit_deficit`, `arc_choice_matters`, `spread_choice_matters`: the shared averaging
  operation, and the two free choices in the archived triangle script.
* `strontium_time`, `gap_for_a_year_and_a_second`: the interaction time in SI integers.

These are statements about finite amplitudes and integer polynomials. None of them
is about gravity. AuthorityEffect: None.
-/

namespace Aleph.TwoShipsClocks

macro "poly_omega" : tactic => `(tactic| ((try simp only [Int.add_mul, Int.mul_add,
  Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm,
  Int.mul_left_comm, Int.neg_mul, Int.mul_neg, Int.neg_neg] at *) <;> omega))

/-! ## The mixed difference -/

/-- `φ₁₁ − φ₁₀ − φ₀₁ + φ₀₀`. -/
def mixed (f : Bool → Bool → Int) : Int :=
  f true true - f true false - f false true + f false false

theorem mixed_reset (f : Bool → Bool → Int) (r c : Bool → Int) :
    mixed (fun j k => f j k + r j + c k) = mixed f := by
  simp only [mixed]; omega

theorem mixed_zero_iff (f : Bool → Bool → Int) :
    mixed f = 0 ↔ ∃ r c : Bool → Int, ∀ j k, f j k = r j + c k := by
  constructor
  · intro h
    refine ⟨fun j => f j false, fun k => f false k - f false false, ?_⟩
    simp only [mixed] at h
    intro j k
    cases j <;> cases k <;> simp only <;> omega
  · intro ⟨r, c, h⟩
    simp only [mixed, h]; omega

/-- Phases read modulo a full turn of `n` units: whole turns `w j k` are free. -/
theorem mixed_reset_mod (f w : Bool → Bool → Int) (r c : Bool → Int) (n : Int) :
    mixed (fun j k => f j k + r j + c k + n * w j k) = mixed f + n * mixed w := by
  simp only [mixed, Int.mul_add, Int.mul_sub]; omega

theorem source_probe_reciprocal (f : Bool → Bool → Int) :
    (f true true - f false true) - (f true false - f false false) = mixed f ∧
    (f true true - f true false) - (f false true - f false false) = mixed f := by
  constructor <;> simp only [mixed] <;> omega

/-- Energy `B(J, J)` of a source `J = S + A j + B k`, for a symmetric biadditive `B`. -/
theorem mixed_of_quadratic_energy {V : Type} (add : V → V → V) (B : V → V → Int)
    (left : ∀ a b c, B (add a b) c = B a c + B b c)
    (right : ∀ a b c, B a (add b c) = B a b + B a c)
    (symm : ∀ a b, B a b = B b a) (S : V) (A C : Bool → V) :
    mixed (fun j k => B (add S (add (A j) (C k))) (add S (add (A j) (C k)))) =
      2 * mixed (fun j k => B (A j) (C k)) := by
  have h : ∀ j k, B (C k) (A j) = B (A j) (C k) := fun j k => symm _ _
  simp only [mixed, left, right, h, symm (A _) S, symm (C _) S]
  omega

theorem battery_beside_clock {V : Type} (add : V → V → V) (B : V → V → Int)
    (left : ∀ a b c, B (add a b) c = B a c + B b c)
    (right : ∀ a b c, B a (add b c) = B a b + B a c)
    (symm : ∀ a b, B a b = B b a) (S : V) (A C : Bool → V)
    (same : A true = A false) :
    mixed (fun j k => B (add S (add (A j) (C k))) (add S (add (A j) (C k)))) = 0 := by
  rw [mixed_of_quadratic_energy add B left right symm]
  simp only [mixed, same]; omega

/-! ## The score as an operator -/

abbrev M2 := Bool → Bool → Int
def X : M2 := fun i j => if i = j then 0 else 1
def Z : M2 := fun i j => if i = j then (if i then -1 else 1) else 0
def A0 : M2 := fun i j => -X i j
def A1 : M2 := Z
/-- `√2 B₀` and `√2 B₁`. -/
def B0 : M2 := fun i j => Z i j + X i j
def B1 : M2 := fun i j => Z i j - X i j

/-- `√2·S = 2(−X⊗Z + Z⊗X)`, entry by entry. -/
theorem score_operator (i j k l : Bool) :
    A0 i j * B0 k l + A0 i j * B1 k l + A1 i j * B0 k l - A1 i j * B1 k l =
      2 * (-(X i j * Z k l) + Z i j * X k l) := by
  revert i j k l; decide

/-! ## The four amplitudes

Amplitudes are integer pairs `(re, im)`. The state is
`(n, 0), b·(n, 0), a·(n, 0), a·b·(c, s)` for local quarter turns `a, b`; its norm is
`4n²` when `c² + s² = n²`. -/

abbrev C := Int × Int
def cmul (p q : C) : C := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
/-- `Re (p̄ q)` and `Im (p̄ q)`. -/
def dotRe (p q : C) : Int := p.1 * q.1 + p.2 * q.2
def dotIm (p q : C) : Int := p.1 * q.2 - p.2 * q.1

def amp (a b : C) (n c s : Int) : Bool → Bool → C
  | false, false => (n, 0)
  | false, true => cmul b (n, 0)
  | true, false => cmul a (n, 0)
  | true, true => cmul (cmul a b) (c, s)

def XZ (p : Bool → Bool → C) : Int :=
  2 * dotRe (p false false) (p true false) - 2 * dotRe (p false true) (p true true)
def ZX (p : Bool → Bool → C) : Int :=
  2 * dotRe (p false false) (p false true) - 2 * dotRe (p true false) (p true true)
def YZ (p : Bool → Bool → C) : Int :=
  2 * dotIm (p false false) (p true false) - 2 * dotIm (p false true) (p true true)
def norm (p : Bool → Bool → C) : Int :=
  dotRe (p false false) (p false false) + dotRe (p false true) (p false true) +
  dotRe (p true false) (p true false) + dotRe (p true true) (p true true)
/-- `√2·S` times the norm. -/
def rootScore (p : Bool → Bool → C) : Int := 2 * (-(XZ p) + ZX p)

/-- Itineraries: the traveller's hand gets half a turn. -/
def aliceTravels := amp (-1, 0) (1, 0)
def bobTravels := amp (1, 0) (-1, 0)
def nobodyTravels := amp (1, 0) (1, 0)
/-- Alice travels, then advances her analyzer phase by a quarter turn. -/
def aliceQuarter := amp (0, -1) (1, 0)

macro "amp_simp" : tactic => `(tactic| simp only [rootScore, XZ, ZX, YZ, norm, dotRe, dotIm,
  aliceTravels, bobTravels, nobodyTravels, aliceQuarter, amp, cmul, Int.mul_zero, Int.zero_mul,
  Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.sub_zero, Int.add_zero, Int.zero_add,
  Int.zero_sub, Int.neg_neg, Int.neg_zero, Int.sub_neg])

theorem norm_alice (n c s : Int) (h : c * c + s * s = n * n) :
    norm (aliceTravels n c s) = 4 * (n * n) := by amp_simp; omega

theorem xz_alice (n c s : Int) :
    XZ (aliceTravels n c s) = -(2 * (n * n - n * c)) := by amp_simp; omega
theorem zx_alice (n c s : Int) :
    ZX (aliceTravels n c s) = 2 * (n * n - n * c) := by amp_simp; omega

theorem score_alice (n c s : Int) :
    rootScore (aliceTravels n c s) = 8 * (n * n - n * c) := by amp_simp; omega
theorem score_bob (n c s : Int) :
    rootScore (bobTravels n c s) = -(8 * (n * n - n * c)) := by amp_simp; omega
theorem score_no_aging (n c s : Int) :
    rootScore (nobodyTravels n c s) = 0 := by amp_simp; omega
theorem score_no_interaction (n : Int) :
    rootScore (aliceTravels n n 0) = 0 ∧ rootScore (bobTravels n n 0) = 0 := by
  constructor <;> amp_simp <;> omega
theorem score_quarter (n c s : Int) :
    rootScore (aliceQuarter n c s) = 4 * (n * n - n * c) + 4 * (n * s) := by amp_simp; omega

/-- Half a turn of joint phase: `√2·S = 4, −4, 2` in units of the norm `4n²`. -/
theorem score_alice_pi (n : Int) :
    rootScore (aliceTravels n (-n) 0) = 4 * (4 * (n * n)) := by
  rw [score_alice, Int.mul_neg]; omega
theorem score_bob_pi (n : Int) :
    rootScore (bobTravels n (-n) 0) = -(4 * (4 * (n * n))) := by
  rw [score_bob, Int.mul_neg]; omega
theorem score_quarter_pi (n : Int) :
    rootScore (aliceQuarter n (-n) 0) = 2 * (4 * (n * n)) := by
  rw [score_quarter, Int.mul_neg, Int.mul_zero]; omega
/-- Half the dwell gives the same score as the quarter turn. -/
theorem score_half_dwell (n : Int) :
    rootScore (aliceTravels n 0 n) = 2 * (4 * (n * n)) := by
  rw [score_alice, Int.mul_zero]; omega
/-- The two are told apart by the setting-resolved correlators. -/
theorem half_scores_differ :
    XZ (aliceQuarter 1 (-1) 0) = 0 ∧ ZX (aliceQuarter 1 (-1) 0) = 4 ∧
    XZ (aliceTravels 1 0 1) = -2 ∧ ZX (aliceTravels 1 0 1) = 2 := by decide

/-- `⟨YZ⟩ = + sin χ / 2` when Alice travels. -/
theorem yz_alice (n c s : Int) : YZ (aliceTravels n c s) = 2 * (n * s) := by amp_simp
/-- `⟨YZ⟩ = − sin χ / 2` when nobody travels. -/
theorem yz_no_aging (n c s : Int) : YZ (nobodyTravels n c s) = -(2 * (n * s)) := by amp_simp

/-! ## Visibility and concurrence -/

/-- `|n + c + is|² + |n − c − is|² = 4n²`: Bob's fringe visibility² plus the squared
concurrence, both times `4n²`. -/
theorem visibility_concurrence (n c s : Int) (h : c * c + s * s = n * n) :
    ((n + c) * (n + c) + s * s) + ((n - c) * (n - c) + s * s) = 4 * (n * n) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm c n]; omega

/-- On the Alice itinerary the score is `2√2` times the squared concurrence. -/
theorem visibility_score_link (n c s : Int) (h : c * c + s * s = n * n) :
    rootScore (aliceTravels n c s) + 4 * ((n + c) * (n + c) + s * s) = 4 * (4 * (n * n)) := by
  rw [score_alice]
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm c n]; omega

/-! ## The separable bound with these analyzers -/

theorem square_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Lagrange's identity. -/
theorem lagrange (x₁ z₁ x₂ z₂ : Int) :
    (z₁ * x₂ - x₁ * z₂) * (z₁ * x₂ - x₁ * z₂) + (x₁ * x₂ + z₁ * z₂) * (x₁ * x₂ + z₁ * z₂) =
      (x₁ * x₁ + z₁ * z₁) * (x₂ * x₂ + z₂ * z₂) := by poly_omega

/-- One product state, Bloch components scaled by `n`: `−x₁z₂ + z₁x₂ ≤ n²`. -/
theorem product_bound (n x₁ z₁ x₂ z₂ : Int) (h₁ : x₁ * x₁ + z₁ * z₁ ≤ n * n)
    (h₂ : x₂ * x₂ + z₂ * z₂ ≤ n * n) : -(x₁ * z₂) + z₁ * x₂ ≤ n * n := by
  have hn : 0 ≤ n * n := square_nonneg n
  have hp : 0 ≤ x₂ * x₂ + z₂ * z₂ :=
    Int.add_nonneg (square_nonneg _) (square_nonneg _)
  have hl := lagrange x₁ z₁ x₂ z₂
  have hq := square_nonneg (x₁ * x₂ + z₁ * z₂)
  have hb : (x₁ * x₁ + z₁ * z₁) * (x₂ * x₂ + z₂ * z₂) ≤ (n * n) * (n * n) :=
    Int.mul_le_mul h₁ h₂ hp hn
  have hk : (z₁ * x₂ - x₁ * z₂) * (z₁ * x₂ - x₁ * z₂) ≤ (n * n) * (n * n) := by omega
  rcases Int.lt_or_le (n * n) (z₁ * x₂ - x₁ * z₂) with hgt | hle
  · have := Int.mul_self_lt_mul_self hn hgt
    omega
  · omega

/-- Weighted Bloch data of a mixture of product states. -/
structure Part where
  (w x₁ z₁ x₂ z₂ : Int)

def weight : List Part → Int
  | [] => 0
  | p :: l => p.w + weight l
def witness : List Part → Int
  | [] => 0
  | p :: l => p.w * (-(p.x₁ * p.z₂) + p.z₁ * p.x₂) + witness l

/-- Every separable state: `−⟨XZ⟩ + ⟨ZX⟩ ≤ 1`, hence `S ≤ √2`. -/
theorem mixture_bound (n : Int) (l : List Part)
    (h : ∀ p ∈ l, 0 ≤ p.w ∧ p.x₁ * p.x₁ + p.z₁ * p.z₁ ≤ n * n ∧
      p.x₂ * p.x₂ + p.z₂ * p.z₂ ≤ n * n) :
    witness l ≤ weight l * (n * n) := by
  induction l with
  | nil => simp only [witness, weight, Int.zero_mul]; exact Int.le_refl _
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hb := Int.mul_le_mul_of_nonneg_left (product_bound n _ _ _ _ hp.2.1 hp.2.2) hp.1
    simp only [witness, weight, Int.add_mul]
    omega

/-- Read Alice's energy and flip Bob on `1`: the mixture `|0,+⟩, |1,−⟩` attains it. -/
theorem feedback_attains :
    witness [⟨1, 0, 1, 1, 0⟩, ⟨1, 0, -1, -1, 0⟩] = weight [⟨1, 0, 1, 1, 0⟩, ⟨1, 0, -1, -1, 0⟩] := by
  decide

/-! ## Two couplings -/

/-- Any two readings are fitted by some pair of couplings (`g` gravitational, `a`
electromagnetic, unit gaps; the second run reverses one charge gap). Readings are
doubled so the solution is integral. -/
theorem couplings_fit_any_pair (p m : Int) :
    ∃ g a : Int, g - a = 2 * p ∧ g + a = 2 * m := ⟨p + m, m - p, by omega, by omega⟩

theorem shared_coupling_factorizes (g a b c d : Int) :
    (g * (a * b)) * (g * (c * d)) = (g * (a * c)) * (g * (b * d)) := by
  simp only [Int.mul_comm, Int.mul_left_comm]

/-- A rival with its own coupling per pair need not factorize. -/
theorem free_pair_couplings_need_not : ∃ ab cd ac bd : Int, ab * cd ≠ ac * bd :=
  ⟨2, 1, 1, 1, by decide⟩

/-! ## Leaked branch records -/

def scale (x : Int) (p : C) : C := (x * p.1, x * p.2)
theorem dotRe_scale (x y : Int) (p q : C) :
    dotRe (scale x p) (scale y q) = (x * y) * dotRe p q := by
  simp only [dotRe, scale, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]

/-- A pointer beside each ship: branch `j` of Alice leaves the pointer in the plane vector
`eA j`, branch `k` of Bob in `eB k`. Component `(α, β)` of the joint state. -/
def leaked (p : Bool → Bool → C) (eA eB : Bool → Bool → Int) (α β j k : Bool) : C :=
  scale (eA j α * eB k β) (p j k)
def overlap (e : Bool → Bool → Int) (j j' : Bool) : Int :=
  e j false * e j' false + e j true * e j' true
/-- Reading that ignores the pointers: sum over their components. -/
def unread (f : (Bool → Bool → C) → Int) (p : Bool → Bool → C) (eA eB : Bool → Bool → Int) :
    Int :=
  f (leaked p eA eB false false) + f (leaked p eA eB false true) +
    f (leaked p eA eB true false) + f (leaked p eA eB true true)

theorem sum_products (x x' y y' z z' w w' d : Int) :
    ((x * z) * (y * w)) * d + ((x * z') * (y * w')) * d + ((x' * z) * (y' * w)) * d +
      ((x' * z') * (y' * w')) * d = ((x * y + x' * y') * (z * w + z' * w')) * d := by poly_omega

/-- The leak multiplies each off-diagonal reading by the overlap of the two pointer
states: Alice's coherence in `XZ`, Bob's in `ZX`. Pointer lengths squared are `m`. -/
theorem leak_multiplies_coherence (p : Bool → Bool → C) (eA eB : Bool → Bool → Int) (m : Int)
    (ha : ∀ j, overlap eA j j = m) (hb : ∀ k, overlap eB k k = m) :
    unread XZ p eA eB = (overlap eA false true * m) * XZ p ∧
      unread ZX p eA eB = (overlap eB false true * m) * ZX p := by
  have a0 := sum_products (eA false false) (eA false true) (eA true false) (eA true true)
    (eB false false) (eB false true) (eB false false) (eB false true)
    (dotRe (p false false) (p true false))
  have a1 := sum_products (eA false false) (eA false true) (eA true false) (eA true true)
    (eB true false) (eB true true) (eB true false) (eB true true)
    (dotRe (p false true) (p true true))
  have b0 := sum_products (eA false false) (eA false true) (eA false false) (eA false true)
    (eB false false) (eB false true) (eB true false) (eB true true)
    (dotRe (p false false) (p false true))
  have b1 := sum_products (eA true false) (eA true true) (eA true false) (eA true true)
    (eB false false) (eB false true) (eB true false) (eB true true)
    (dotRe (p true false) (p true true))
  have hB0 := hb false
  have hB1 := hb true
  have hA0 := ha false
  have hA1 := ha true
  simp only [overlap] at hB0 hB1 hA0 hA1
  rw [hB0] at a0
  rw [hB1] at a1
  rw [hA0] at b0
  rw [hA1] at b1
  have f (k t : Int) : k * (2 * t) = 2 * (k * t) := Int.mul_left_comm ..
  constructor
  · simp only [unread, XZ, leaked, dotRe_scale, overlap, Int.mul_sub, f]; omega
  · rw [Int.mul_comm (overlap eB false true) m]
    simp only [unread, ZX, leaked, dotRe_scale, overlap, Int.mul_sub, f]; omega

/-- Half a turn on Alice's itinerary: `S = √2(v_A + v_B)`, with `v = overlap/m`. The norm
of the joint state is `4n²m²`. -/
theorem coherence_budget (n m : Int) (eA eB : Bool → Bool → Int)
    (ha : ∀ j, overlap eA j j = m) (hb : ∀ k, overlap eB k k = m) :
    2 * (-(unread XZ (aliceTravels n (-n) 0) eA eB) + unread ZX (aliceTravels n (-n) 0) eA eB) =
      2 * ((overlap eA false true * m + overlap eB false true * m) * (4 * (n * n))) := by
  have h := leak_multiplies_coherence (aliceTravels n (-n) 0) eA eB m ha hb
  have x : XZ (aliceTravels n (-n) 0) = -(4 * (n * n)) := by
    rw [xz_alice, Int.mul_neg]; omega
  have z : ZX (aliceTravels n (-n) 0) = 4 * (n * n) := by
    rw [zx_alice, Int.mul_neg]; omega
  rw [h.1, h.2, x, z, Int.mul_neg, Int.neg_neg, Int.add_mul]

/-- Equal coherences `v/m`: above `√2` needs `v/m > 1/2`; above `2` needs `(v/m)² > 1/2`.
`S² = 2(2v/m)²`. -/
theorem equal_coherence_thresholds (v m : Int) :
    (m < v + v ↔ m < 2 * v) ∧ (4 * (m * m) < 2 * (4 * (v * v)) ↔ m * m < 2 * (v * v)) := by
  constructor <;> constructor <;> intro h <;> omega

/-! ## The hidden bus -/

def conj (p : C) : C := (p.1, -p.2)
/-- A bus gives `half` to each excited clock and takes one `half` back when the two bits
differ. Factors not applied are written as the length `n`. -/
def bus (half : C) (n : Int) (j k : Bool) : C :=
  cmul (cmul (if j then half else (n, 0)) (if k then half else (n, 0)))
    (if xor j k then conj half else (n, 0))

/-- The bus is the joint phase `half²` on `|11⟩` and nothing else: the same state as the
gravitational account, on every itinerary and for every reading made at the ships. -/
theorem bus_is_joint_phase (n c s : Int) (h : c * c + s * s = n * n) (j k : Bool) :
    bus (c, s) n j k =
      cmul (n, 0) (if j && k then cmul (c, s) (c, s) else (n * n, 0)) := by
  cases j <;> cases k <;> apply Prod.ext <;>
    simp only [bus, cmul, conj, Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, ite_true,
      ite_false, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add]
  all_goals first
    | rfl
    | (simp only [Int.mul_comm, Int.mul_left_comm]; done)
    | (rw [← h]; poly_omega)
    | poly_omega

/-! ## Averaging a phase over what the record leaves out -/

/-- `1 − |½(1 + e^{iχ})|² = (1 − cos χ)/2`, scale `4n²`. With `score_alice` this is
`S = 2√2 D`. -/
theorem partner_bit_deficit (n c s : Int) (h : c * c + s * s = n * n) :
    4 * (n * n) - ((n + c) * (n + c) + s * s) = 2 * (n * n - n * c) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm c n]; omega
/-- Squared arc amplitudes `n² sin²(π/n)/π²`: `9/π²` for a sixth of a turn, `27/(4π²)` for
a third. No value `p` of `π²` makes them equal. -/
theorem arc_choice_matters (p : Int) : 4 * (p - 9) ≠ 4 * p - 27 := by omega
/-- `4π` and `2π²` differ for every ratio `a/b > 2`. -/
theorem spread_choice_matters (a b : Int) (hb : 0 < b) (h : 2 * b < a) :
    4 * (a * b) ≠ 2 * (a * a) := by
  have := Int.mul_lt_mul_of_pos_left h (show 0 < a by omega)
  rw [Int.mul_left_comm] at this
  omega

/-! ## Interaction time in SI units

`T_π = h R c⁴/(2 G ε²)` with `h = 662607015e−42`, `G = 667430e−16`, `c = 299792458`,
`R = 10⁻³`, and `ε = hν` for a clock of frequency `ν`. -/

/-- Strontium, `ν = 429228004229873`: between `4.9e44` and `5.0e44` seconds. -/
theorem strontium_time :
    49 * 10 ^ 43 * (2 * 667430 * 662607015 * 429228004229873 ^ 2) < 299792458 ^ 4 * 10 ^ 55 ∧
      299792458 ^ 4 * 10 ^ 55 < 50 * 10 ^ 43 * (2 * 667430 * 662607015 * 429228004229873 ^ 2) := by
  decide
/-- `ε² = hRc⁴/(2GT)`. One Julian year needs a gap between `1.12` and `1.13` joules, one
second between `6.33` and `6.34` kilojoules. -/
theorem gap_for_a_year_and_a_second :
    (112 ^ 2 * (2 * 667430 * 31557600 * 10 ^ 25) < 662607015 * 299792458 ^ 4 ∧
      662607015 * 299792458 ^ 4 < 113 ^ 2 * (2 * 667430 * 31557600 * 10 ^ 25)) ∧
    (633 ^ 2 * (2 * 667430 * 10 ^ 31) < 662607015 * 299792458 ^ 4 ∧
      662607015 * 299792458 ^ 4 < 634 ^ 2 * (2 * 667430 * 10 ^ 31)) := by decide

end Aleph.TwoShipsClocks
