/-!
# Two gravitating clocks: the mixed phase and the reunion score

Finite exact companion of the Rust crate `src/physics/relativity/two_ships`
(Two Ships, section 8). Two clocks each carry one energy bit. A joint phase acts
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

end Aleph.TwoShipsClocks
