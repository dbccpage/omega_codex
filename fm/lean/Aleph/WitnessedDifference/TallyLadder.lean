/-!
# Tally ladder: exact gluing of repeated isotropic Bell reports (core Int)

Isotropic binary Bell report: correlators `c, c, c, -c` for the contexts
`(A0,B0), (A0,B1), (A1,B0), (A1,B1)`, uniform marginals, `c = p/d`. The single-run rung
(DER-9161, DER-9165) says one positive joint of the four tests exists iff `2p ≤ d`.

This module climbs the tally ladder. A reader who records only tallies `T_X` (the sum of
`N` independent single-run outcomes `±1` of test `X`) asks whether one positive joint of the
four tallies reproduces the four observed pair tables exactly, where each pair table is the
`N`-fold convolution of the single-run table `(1 + a b E)/4`.

* `N = 2` (tallies in `{-2,0,2}`): the tallies glue iff `p² + 4pd ≤ 3d²`, i.e.
  `c ≤ √7 - 2 ≈ 0.6458` (`two_run_iff`). Necessity is the integer two-run inequality
  `2·#{contexts with (a,b) ≠ (0,0)} - S_T ≥ 0` on every assignment (`two_run_pointwise`);
  sufficiency is an explicit symmetric joint in two families (`famA`, `famB`).
* `N = 3` (tallies in `{-3,-1,1,3}`): the tallies glue iff `p³ + 3pd² ≤ 2d³`, i.e.
  `c³ + 3c ≤ 2`, `c ≤ 0.5961` (`three_run_iff`). Necessity is CHSH on majority votes
  (`three_run_cap`); sufficiency is two explicit symmetric joints (`famLowTab`, `famHighTab`).
* Every `N ≥ 1` (tallies in `{-N, …, N}`, tables `tabN` built from all `4^N` run lists):
  gluing forces `2p² < d²`, i.e. `|c| < 1/√2` (`all_runs_cap`). The proof pairs the sum of
  two squares `(d A0 - p(B0+B1))² + (d A1 - p(B0-B1))²` with the tables, which gives
  `2R(d² - 2p²)` with `R > 0` the second moment of a tally, and uses that `d² = 2p²` has
  no integer solution with `d ≠ 0` (`sq_two_zero`). `N ≥ 1` is needed: at zero runs every
  report glues (`zero_runs_glue`).
* The two rungs in the form of `all_runs_cap`. `tabN_two` and `tabN_three` identify `tabN`
  with the two- and three-run tables on the right-parity cells (`vals2`, `vals3`);
  `tabN_parity` shows that every other cell of `tabN` is `0`. So a nonnegative joint on
  `{-N, …, N}⁴` with these tables vanishes off the right-parity grid, and a joint on that grid
  extends by zero (`glue_parity`). `two_run_iff_tabN` and `three_run_iff_tabN` restate both
  iffs with the hypothesis of `all_runs_cap`, read at `(4d, 4p)` and `(2d, 2p)`: the same
  report `c = p/d` at the scales of `tab2` and of `8·tab3` (`tabN_scale`).

Receipts. Independent repetition inside each context (the convolution tables), one positive
joint of the four tallies, integer scaling. No Gaussian, no limit, no reals, no inner
product. `√7 - 2`, the cubic root and `1/√2` appear only through integer inequalities.

Scale. A table entry at scale `s` is the probability times `s`. Two-run tables use atoms
`X = d², Y = p², Z = pd` and scale `256 X`; three-run tables use atoms
`U = d³, V = d²p, W = dp², Q = p³` and scale `64 U` (the three-run joints are stated at
eight times that scale); `tabN` has scale `(4d)^N`, and
`tabN N (m d) (m p) = m^N · tabN N d p` (`tabN_scale`). The two- and three-run tables are
stated by their coefficient vectors (`tab2C`, `tab3C`); `tab2_conv` and `tab3_conv` prove
they are the `N`-fold convolutions of the single-run table `d + s a b p` (scale `4d`).

Not claimed here: that the supremum of gluing `c` at a given `N ≥ 4` is strictly below
`1/√2` (`all_runs_cap` bounds each rational `c`), the exact value of the ladder for
`N ≥ 4`, that the maximum over real `c` is attained (`all_runs_cap` is about rational
`c = p/d`), or the limit of the ladder as `N` grows, which is open. Sources: the c-cap
tournament and referee reports of 2026-11-17 (project Library `c_cap_tournament/`).
-/

namespace WitnessedDifference.TallyLadder

abbrev Z4 := Int × Int × Int × Int

/-- Coordinates: `0, 1` are Alice's tests `A0, A1`; `2, 3` are Bob's `B0, B1`. -/
def coord : Nat → Z4 → Int
  | 0, (a, _, _, _) => a
  | 1, (_, a, _, _) => a
  | 2, (_, _, a, _) => a
  | _, (_, _, _, a) => a

/-- Contexts `(Alice coordinate, Bob coordinate, sign of the correlator)`. -/
def ctxs : List (Nat × Nat × Int) := [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, -1)]

def grid (vs : List Int) : List Z4 :=
  vs.flatMap fun a0 => vs.flatMap fun a1 => vs.flatMap fun b0 => vs.map fun b1 => (a0, a1, b0, b1)

def ind (k : Nat × Nat × Int) (a b : Int) (z : Z4) : Int :=
  if coord k.1 z = a ∧ coord k.2.1 z = b then 1 else 0

/-- The observed pair table of a joint `w` on the list `L`. -/
def cell (L : List Z4) (w : Z4 → Int) (k : Nat × Nat × Int) (a b : Int) : Int :=
  (L.map fun z => w z * ind k a b z).sum

/-- A functional written on the pair tables, evaluated on one assignment. -/
def cellForm (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int) (z : Z4) : Int :=
  (ctxs.map fun k => (vs.map fun a => (vs.map fun b => K k a b * ind k a b z).sum).sum).sum

/-- The same functional evaluated on the pair tables of a joint. -/
def pairing (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) : Int :=
  (ctxs.map fun k => (vs.map fun a => (vs.map fun b => K k a b * cell L w k a b).sum).sum).sum

/-! ## List sums -/

theorem sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Pairing a functional with the tables of a joint is the weighted sum of its values. -/
theorem pairing_eq (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) :
    pairing vs K L w = (L.map fun z => w z * cellForm vs K z).sum := by
  induction L with
  | nil =>
    simp only [pairing, cell, List.map_nil, List.sum_nil, Int.mul_zero, sum_map_zero]
  | cons z L ih =>
    have step : pairing vs K (z :: L) w = w z * cellForm vs K z + pairing vs K L w := by
      simp only [pairing, cell, cellForm, List.map_cons, List.sum_cons, Int.mul_add,
        sum_map_add]
      rw [← sum_map_mul_left]
      congr 1
      · apply congrArg List.sum; apply List.map_congr_left; intro k _
        rw [← sum_map_mul_left]
        apply congrArg List.sum; apply List.map_congr_left; intro a _
        rw [← sum_map_mul_left]
        apply congrArg List.sum; apply List.map_congr_left; intro b _
        rw [Int.mul_left_comm]
    rw [step, ih]
    simp only [List.map_cons, List.sum_cons]

/-- A functional that is nonnegative on every assignment is nonnegative on every
    positive joint. -/
theorem pairing_nonneg (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) (hw : ∀ z ∈ L, 0 ≤ w z)
    (hK : ∀ z ∈ L, 0 ≤ cellForm vs K z) : 0 ≤ pairing vs K L w := by
  rw [pairing_eq]
  exact sum_nonneg L _ (fun z hz => Int.mul_nonneg (hw z hz) (hK z hz))

/-- If the tables of `w` agree with `T` on `vs`, the pairing is computed from `T`. -/
theorem pairing_tables (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) (T : Nat × Nat × Int → Int → Int → Int)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vs, ∀ b ∈ vs, cell L w k a b = T k a b) :
    pairing vs K L w =
      (ctxs.map fun k => (vs.map fun a => (vs.map fun b => K k a b * T k a b).sum).sum).sum := by
  unfold pairing
  apply congrArg List.sum; apply List.map_congr_left; intro k hk
  apply congrArg List.sum; apply List.map_congr_left; intro a ha
  apply congrArg List.sum; apply List.map_congr_left; intro b hb
  rw [hc k hk a ha b hb]

/-! ## Two runs -/

def vals2 : List Int := [-2, 0, 2]

def grid2 : List Z4 := grid vals2

theorem grid2_length : grid2.length = 81 := by decide

/-- Coefficients of `X, Y, Z` (`X = d², Y = p², Z = pd`) of the two-run table at scale
    `256 X`, for a context with sign `s`. -/
def tab2C (k : Nat × Nat × Int) (a b : Int) : Int × Int × Int :=
  if a = 0 ∧ b = 0 then (64, 64, 0)
  else if a = 0 ∨ b = 0 then (32, -32, 0)
  else if a * b * k.2.2 > 0 then (16, 16, 32)
  else (16, 16, -32)

def ev3 (X Y Z : Int) (c : Int × Int × Int) : Int := c.1 * X + c.2.1 * Y + c.2.2 * Z

def tab2 (X Y Z : Int) (k : Nat × Nat × Int) (a b : Int) : Int := ev3 X Y Z (tab2C k a b)

/-- The single-run table at scale `4d`: `d + s a b p` for outcomes `a, b ∈ {-1, 1}`. -/
def run1 (d p s a b : Int) : Int := d + s * a * b * p

/-- The two-run convolution at scale `16 d²`. -/
def conv2 (d p : Int) (k : Nat × Nat × Int) (A B : Int) : Int :=
  ([(-1 : Int), 1].map fun a1 => ([(-1 : Int), 1].map fun a2 =>
    ([(-1 : Int), 1].map fun b1 => ([(-1 : Int), 1].map fun b2 =>
      if a1 + a2 = A ∧ b1 + b2 = B then run1 d p k.2.2 a1 b1 * run1 d p k.2.2 a2 b2 else 0).sum).sum).sum).sum

theorem mul_lin2 (d p u v : Int) :
    (d + u * p) * (d + v * p) = ev3 (d*d) (p*p) (p*d) (1, u * v, u + v) := by
  simp only [ev3, Int.add_mul, Int.mul_add, Int.one_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

theorem tab2_conv (d p : Int) :
    ∀ k ∈ ctxs, ∀ A ∈ vals2, ∀ B ∈ vals2,
      tab2 (d*d) (p*p) (p*d) k A B = 16 * conv2 d p k A B := by
  intro k hk A hA B hB
  simp only [conv2, run1, mul_lin2]
  simp only [ctxs, vals2, List.mem_cons, List.not_mem_nil, or_false] at hk hA hB
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl <;>
    simp [tab2, tab2C, ev3] <;> omega

/-- The two-run certificate, written on the pair tables:
    `2·[(a,b) ≠ (0,0)] - s a b`. -/
def K2 (k : Nat × Nat × Int) (a b : Int) : Int :=
  (if a = 0 ∧ b = 0 then 0 else 2) - k.2.2 * a * b

/-- On every assignment of two-run tallies the certificate equals
    `2·#{contexts with (a,b) ≠ (0,0)} - S_T` and is nonnegative. -/
def F2 (z : Z4) : Int :=
  let nz : Int → Int → Int := fun a b => if a = 0 ∧ b = 0 then 0 else 2
  let (a0, a1, b0, b1) := z
  nz a0 b0 + nz a0 b1 + nz a1 b0 + nz a1 b1 - (a0*b0 + a0*b1 + a1*b0 - a1*b1)

theorem two_run_form : ∀ z ∈ grid2, cellForm vals2 K2 z = F2 z := by decide +kernel

theorem two_run_pointwise : ∀ z ∈ grid2, 0 ≤ F2 z := by decide +kernel

/-- Necessity: the two-run tallies of an isotropic report glue only if `Y + 4Z ≤ 3X`. -/
theorem two_run_cap (X Y Z : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid2, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2, cell grid2 w k a b = tab2 X Y Z k a b) :
    Y + 4 * Z ≤ 3 * X := by
  have h0 := pairing_nonneg vals2 K2 grid2 w hw
    (fun z hz => (two_run_form z hz) ▸ two_run_pointwise z hz)
  rw [pairing_tables vals2 K2 grid2 w (tab2 X Y Z) hc] at h0
  simp [ctxs, vals2, K2, tab2, tab2C, ev3] at h0
  omega

/-! ### Two-run joints

Weights are coefficient triples on `X, Y, Z`, constant on the orbits of the sixteen
relabelings that keep the CHSH sum (sign flips and permutations, party exchange
included). -/

def orbFull : List Z4 := [(-2, -2, -2, -2), (-2, -2, -2, 2), (-2, 2, -2, -2), (-2, 2, 2, -2),
  (2, -2, -2, 2), (2, -2, 2, 2), (2, 2, 2, -2), (2, 2, 2, 2)]
def orbThree : List Z4 := [(-2, -2, -2, 0), (-2, 0, -2, -2), (-2, 2, 0, -2), (0, -2, -2, 2),
  (0, 2, 2, -2), (2, -2, 0, 2), (2, 0, 2, 2), (2, 2, 2, 0)]
def orbMixed : List Z4 := [(-2, -2, 0, -2), (-2, -2, 0, 2), (-2, 0, -2, 2), (-2, 0, 2, -2),
  (-2, 2, -2, 0), (-2, 2, 2, 0), (0, -2, -2, -2), (0, -2, 2, 2), (0, 2, -2, -2), (0, 2, 2, 2),
  (2, -2, -2, 0), (2, -2, 2, 0), (2, 0, -2, 2), (2, 0, 2, -2), (2, 2, 0, -2), (2, 2, 0, 2)]
def orbPair : List Z4 := [(-2, -2, 0, 0), (-2, 2, 0, 0), (0, 0, -2, -2), (0, 0, -2, 2),
  (0, 0, 2, -2), (0, 0, 2, 2), (2, -2, 0, 0), (2, 2, 0, 0)]

/-- Family A, for `X ≥ 3Y` (`c ≤ 1/√3`). -/
def famA (z : Z4) : Int × Int × Int :=
  if z = (0, 0, 0, 0) then (64, 64, 0)
  else if z ∈ orbThree then (0, 0, 32)
  else if z ∈ orbMixed then (8, 8, -16)
  else if z ∈ orbPair then (8, -24, 0)
  else (0, 0, 0)

/-- Family B, for `X ≤ 3Y` (`c ≥ 1/√3`). -/
def famB (z : Z4) : Int × Int × Int :=
  if z = (0, 0, 0, 0) then (64, 64, 0)
  else if z ∈ orbFull then (-8, 24, 0)
  else if z ∈ orbThree then (8, -24, 32)
  else if z ∈ orbMixed then (12, -4, -16)
  else (0, 0, 0)

def cellC (L : List Z4) (wc : Z4 → Int × Int × Int) (k : Nat × Nat × Int) (a b : Int) :
    Int × Int × Int :=
  ((L.map fun z => (wc z).1 * ind k a b z).sum, (L.map fun z => (wc z).2.1 * ind k a b z).sum,
    (L.map fun z => (wc z).2.2 * ind k a b z).sum)

theorem cell_lin (X Y Z : Int) (L : List Z4) (wc : Z4 → Int × Int × Int)
    (k : Nat × Nat × Int) (a b : Int) :
    cell L (fun z => ev3 X Y Z (wc z)) k a b = ev3 X Y Z (cellC L wc k a b) := by
  induction L with
  | nil => simp [cell, cellC, ev3]
  | cons z L ih =>
    simp only [cell, cellC, ev3, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold ind
    split <;> simp only [Int.mul_one, Int.mul_zero, Int.add_mul] <;> omega

theorem famA_tables : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2,
    cellC grid2 famA k a b = tab2C k a b := by decide +kernel

theorem famB_tables : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2,
    cellC grid2 famB k a b = tab2C k a b := by decide +kernel

theorem famA_values : ∀ z ∈ grid2,
    famA z ∈ [(64, 64, 0), (0, 0, 32), (8, 8, -16), (8, -24, 0), (0, 0, 0)] := by
  decide +kernel

theorem famB_values : ∀ z ∈ grid2,
    famB z ∈ [(64, 64, 0), (-8, 24, 0), (8, -24, 32), (12, -4, -16), (0, 0, 0)] := by
  decide +kernel

/-- Sufficiency in atom form. -/
theorem two_run_joint (X Y Z : Int) (hXY : 0 ≤ X + Y) (hZ : 0 ≤ Z) (hsq : 2 * Z ≤ X + Y)
    (hlow : X ≤ 3 * Y → 3 * Y ≤ X + 4 * Z) (hcap : Y + 4 * Z ≤ 3 * X) :
    ∃ w : Z4 → Int, (∀ z ∈ grid2, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2, cell grid2 w k a b = tab2 X Y Z k a b := by
  by_cases h : 3 * Y ≤ X
  · refine ⟨fun z => ev3 X Y Z (famA z), ?_, ?_⟩
    · intro z hz
      have hv := famA_values z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      show 0 ≤ ev3 X Y Z _; rcases hv with hv | hv | hv | hv | hv <;> rw [hv] <;> simp [ev3] <;> omega
    · intro k hk a ha b hb
      rw [cell_lin, famA_tables k hk a ha b hb]; rfl
  · have hl := hlow (by omega)
    refine ⟨fun z => ev3 X Y Z (famB z), ?_, ?_⟩
    · intro z hz
      have hv := famB_values z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      show 0 ≤ ev3 X Y Z _; rcases hv with hv | hv | hv | hv | hv <;> rw [hv] <;> simp [ev3] <;> omega
    · intro k hk a ha b hb
      rw [cell_lin, famB_tables k hk a ha b hb]; rfl

/-! ### The two-run rung in `p, d` -/

theorem sq_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)
    simpa [Int.neg_mul_neg] using this

theorem sq_expand (d p : Int) : (d - p) * (d - p) = d*d - 2*(p*d) + p*p := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm p d]; omega

theorem lowfac_expand (d p : Int) : (d - p) * (d + 3*p) = d*d + 2*(p*d) - 3*(p*p) := by
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm p d, Int.mul_left_comm p 3,
    Int.mul_left_comm d 3]; omega

/-- The two-run rung: for `0 ≤ p`, `0 < d`, the two-run tallies of the isotropic report at
    `c = p/d` glue iff `p² + 4pd ≤ 3d²` (that is, `c ≤ √7 - 2`). -/
theorem two_run_iff (d p : Int) (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ w : Z4 → Int, (∀ z ∈ grid2, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2, cell grid2 w k a b = tab2 (d*d) (p*p) (p*d) k a b)
      ↔ p*p + 4*(p*d) ≤ 3*(d*d) := by
  constructor
  · rintro ⟨w, hw, hc⟩
    exact two_run_cap _ _ _ w hw hc
  · intro hcap
    have hdd : 0 ≤ d*d := Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)
    have hpp : 0 ≤ p*p := Int.mul_nonneg hp hp
    have hpd : 0 ≤ p*d := Int.mul_nonneg hp (Int.le_of_lt hd)
    have hsq : 0 ≤ (d - p) * (d - p) := sq_self_nonneg (d - p)
    rw [sq_expand] at hsq
    have hpled : p ≤ d := by
      refine Int.not_lt.mp ?_
      intro hlt
      have h1 : d*d < p*d := Int.mul_lt_mul_of_pos_right hlt hd
      have h2 : p*d < p*p := Int.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    have hlowf : 0 ≤ (d - p) * (d + 3*p) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [lowfac_expand] at hlowf
    exact two_run_joint _ _ _ (by omega) hpd (by omega) (fun _ => by omega) hcap

/-- Fixtures: `c = 1/2` and `c = 3/5` glue at two runs; `c = 13/20` does not
    (`169 + 1040 > 1200`), although `13/20 < 1/√2`. -/
theorem fixture_half : (1:Int)*1 + 4*(1*2) ≤ 3*(2*2) := by decide
theorem fixture_three_fifths : (3:Int)*3 + 4*(3*5) ≤ 3*(5*5) := by decide
theorem fixture_thirteen_twentieths : ¬ ((13:Int)*13 + 4*(13*20) ≤ 3*(20*20)) := by decide
theorem fixture_below_cap : (2:Int) * (13*13) < 20*20 := by decide

/-! ## Three runs -/

def vals3 : List Int := [-3, -1, 1, 3]

def grid3 : List Z4 := grid vals3

theorem grid3_length : grid3.length = 256 := by decide +kernel

def sgn (a : Int) : Int := if 0 < a then 1 else -1

/-- Coefficients of `U = d³, V = d²p, W = dp², Q = p³` of the three-run table at scale
    `64 U`, for a context with sign `s` (`s = -1` flips the odd powers of `p`). -/
def tab3C (k : Nat × Nat × Int) (a b : Int) : Int × Int × Int × Int :=
  let s := k.2.2
  let base : Int × Int × Int × Int :=
    if (a = 3 ∧ b = 3) ∨ (a = -3 ∧ b = -3) then (1, 3, 3, 1)
    else if (a = 3 ∧ b = -3) ∨ (a = -3 ∧ b = 3) then (1, -3, 3, -1)
    else if (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) then (9, 3, 3, 9)
    else if (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) then (9, -3, 3, -9)
    else if (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = -3 ∧ b = -1) ∨ (a = -1 ∧ b = -3)
      then (3, 3, -3, -3)
    else (3, -3, -3, 3)
  (base.1, s * base.2.1, base.2.2.1, s * base.2.2.2)

def ev4 (U V W Q : Int) (c : Int × Int × Int × Int) : Int :=
  c.1 * U + c.2.1 * V + c.2.2.1 * W + c.2.2.2 * Q

def tab3 (U V W Q : Int) (k : Nat × Nat × Int) (a b : Int) : Int := ev4 U V W Q (tab3C k a b)

/-- The three-run convolution at scale `64 d³`. -/
def conv3 (d p : Int) (k : Nat × Nat × Int) (A B : Int) : Int :=
  let pm : List Int := [-1, 1]
  (pm.map fun a1 => (pm.map fun a2 => (pm.map fun a3 =>
    (pm.map fun b1 => (pm.map fun b2 => (pm.map fun b3 =>
      if a1 + a2 + a3 = A ∧ b1 + b2 + b3 = B then
        run1 d p k.2.2 a1 b1 * run1 d p k.2.2 a2 b2 * run1 d p k.2.2 a3 b3 else 0).sum).sum).sum).sum).sum).sum

theorem mul_lin3 (d p u v x : Int) :
    (d + u * p) * (d + v * p) * (d + x * p) =
      ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p) (1, u + v + x, u * v + u * x + v * x, u * v * x) := by
  simp only [ev4, Int.add_mul, Int.mul_add, Int.one_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

theorem tab3_conv (d p : Int) :
    ∀ k ∈ ctxs, ∀ A ∈ vals3, ∀ B ∈ vals3,
      tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k A B = conv3 d p k A B := by
  intro k hk A hA B hB
  simp only [conv3, run1, mul_lin3]
  simp only [ctxs, vals3, List.mem_cons, List.not_mem_nil, or_false] at hk hA hB
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl | rfl <;>
    simp [tab3, tab3C, ev4] <;> omega

/-- CHSH on majority votes, written on the pair tables: `1 - 2 s sgn(a) sgn(b)`. -/
def K3 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 2 * k.2.2 * sgn a * sgn b

/-- On every assignment of three-run tallies the certificate equals `4 - 2 S(sgn)`, and
    `S(sgn) ≤ 2` because the signs are four values `±1`. -/
def F3 (z : Z4) : Int :=
  let (a0, a1, b0, b1) := z
  4 - 2 * (sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1)

theorem three_run_form : ∀ z ∈ grid3, cellForm vals3 K3 z = F3 z := by decide +kernel

theorem three_run_pointwise : ∀ z ∈ grid3, 0 ≤ F3 z := by decide +kernel

/-- Necessity in atom form: `3V + Q ≤ 2U`. -/
theorem three_run_cap_atoms (U V W Q : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid3, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3, cell grid3 w k a b = tab3 U V W Q k a b) :
    3 * V + Q ≤ 2 * U := by
  have h0 := pairing_nonneg vals3 K3 grid3 w hw
    (fun z hz => (three_run_form z hz) ▸ three_run_pointwise z hz)
  rw [pairing_tables vals3 K3 grid3 w (tab3 U V W Q) hc] at h0
  simp [ctxs, vals3, K3, sgn, tab3, tab3C, ev4] at h0
  omega

/-- The three-run cap: gluing at `c = p/d` forces `p³ + 3pd² ≤ 2d³` (`c³ + 3c ≤ 2`). -/
theorem three_run_cap (d p : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid3, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
      cell grid3 w k a b = tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k a b) :
    p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by
  have := three_run_cap_atoms _ _ _ _ w hw hc
  omega

/-- Fixtures: `c = 3/5` glues at two runs but is refused at three (`27 + 225 > 250`);
    `c = 59/100` passes the three-run cap. -/
theorem fixture_three_fifths_refused_at_three : ¬ ((3:Int)*3*3 + 3*(5*5*3) ≤ 2*(5*5*5)) := by
  decide
theorem fixture_59_passes_at_three : (59:Int)*59*59 + 3*(100*100*59) ≤ 2*(100*100*100) := by
  decide

/-! ## Three runs: the converse

Two joints, each constant on the orbits of the sixteen relabelings that keep the CHSH sum,
with weights that are integer coefficient vectors on `U, V, W, Q`. They reproduce eight
times the three-run tables. `famLow` is nonnegative for `2p ≤ d`; `famHigh` for
`d ≤ 2p` under the three-run cap. Their weights were found by a linear program in exact
rationals and are checked here, not trusted. -/

/-- The weight a table of `(orbit, coefficients)` gives to an assignment. -/
def pick (F : List (List Z4 × (Int × Int × Int × Int))) (z : Z4) : Int × Int × Int × Int :=
  match F.find? (fun e => decide (z ∈ e.1)) with
  | some e => e.2
  | none => (0, 0, 0, 0)

def cellC4 (L : List Z4) (wc : Z4 → Int × Int × Int × Int) (k : Nat × Nat × Int) (a b : Int) :
    Int × Int × Int × Int :=
  ((L.map fun z => (wc z).1 * ind k a b z).sum, (L.map fun z => (wc z).2.1 * ind k a b z).sum,
    (L.map fun z => (wc z).2.2.1 * ind k a b z).sum, (L.map fun z => (wc z).2.2.2 * ind k a b z).sum)

def sc8 (c : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (8 * c.1, 8 * c.2.1, 8 * c.2.2.1, 8 * c.2.2.2)

theorem cell_lin4 (U V W Q : Int) (L : List Z4) (wc : Z4 → Int × Int × Int × Int)
    (k : Nat × Nat × Int) (a b : Int) :
    cell L (fun z => ev4 U V W Q (wc z)) k a b = ev4 U V W Q (cellC4 L wc k a b) := by
  induction L with
  | nil => simp [cell, cellC4, ev4]
  | cons z L ih =>
    simp only [cell, cellC4, ev4, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold ind
    split <;> simp only [Int.mul_one, Int.mul_zero, Int.add_mul] <;> omega

theorem ev4_sc8 (U V W Q : Int) (c : Int × Int × Int × Int) :
    ev4 U V W Q (sc8 c) = 8 * ev4 U V W Q c := by
  simp only [ev4, sc8, Int.mul_assoc]; omega

def famLowO0 : List Z4 := [(-3, -3, -3, -3), (-3, -3, -3, 3), (-3, 3, -3, -3), (-3, 3, 3, -3), (3, -3, -3, 3), (3, -3, 3, 3), (3, 3, 3, -3), (3, 3, 3, 3)]
def famLowO1 : List Z4 := [(-3, -3, -3, -1), (-3, -3, -3, 1), (-3, -1, -3, -3), (-3, 1, -3, -3), (-3, 3, -1, -3), (-3, 3, 1, -3), (-1, -3, -3, 3), (-1, 3, 3, -3), (1, -3, -3, 3), (1, 3, 3, -3), (3, -3, -1, 3), (3, -3, 1, 3), (3, -1, 3, 3), (3, 1, 3, 3), (3, 3, 3, -1), (3, 3, 3, 1)]
def famLowO2 : List Z4 := [(-3, -3, -1, -1), (-3, -3, -1, 1), (-3, 3, -1, -1), (-3, 3, 1, -1), (-1, -1, -3, -3), (-1, -1, -3, 3), (-1, 1, -3, -3), (-1, 1, 3, -3), (1, -1, -3, 3), (1, -1, 3, 3), (1, 1, 3, -3), (1, 1, 3, 3), (3, -3, -1, 1), (3, -3, 1, 1), (3, 3, 1, -1), (3, 3, 1, 1)]
def famLowO3 : List Z4 := [(-3, -3, 1, -3), (-3, -3, 1, 3), (-3, -1, 3, -3), (-3, 1, -3, 3), (-3, 3, -3, 1), (-3, 3, 3, 1), (-1, -3, 3, 3), (-1, 3, 3, 3), (1, -3, -3, -3), (1, 3, -3, -3), (3, -3, -3, -1), (3, -3, 3, -1), (3, -1, 3, -3), (3, 1, -3, 3), (3, 3, -1, -3), (3, 3, -1, 3)]
def famLowO4 : List Z4 := [(-3, -1, -3, -1), (-3, 1, -1, -3), (-1, -3, -3, 1), (-1, 3, 1, -3), (1, -3, -1, 3), (1, 3, 3, -1), (3, -1, 1, 3), (3, 1, 3, 1)]
def famLowO5 : List Z4 := [(-3, -1, -1, -1), (-3, 1, -1, -1), (-1, -3, -1, 1), (-1, -1, -3, -1), (-1, -1, -3, 1), (-1, 1, -1, -3), (-1, 1, 1, -3), (-1, 3, 1, -1), (1, -3, -1, 1), (1, -1, -1, 3), (1, -1, 1, 3), (1, 1, 3, -1), (1, 1, 3, 1), (1, 3, 1, -1), (3, -1, 1, 1), (3, 1, 1, 1)]
def famLowO6 : List Z4 := [(-3, -1, -1, 1), (-3, 1, 1, -1), (-1, -3, -1, -1), (-1, -1, -1, -3), (-1, -1, -1, 3), (-1, 1, -3, -1), (-1, 1, 3, -1), (-1, 3, -1, -1), (1, -3, 1, 1), (1, -1, -3, 1), (1, -1, 3, 1), (1, 1, 1, -3), (1, 1, 1, 3), (1, 3, 1, 1), (3, -1, -1, 1), (3, 1, 1, -1)]
def famLowO7 : List Z4 := [(-3, -1, -1, 3), (-3, 1, 3, -1), (-1, -3, -1, -3), (-1, 3, -3, -1), (1, -3, 3, 1), (1, 3, 1, 3), (3, -1, -3, 1), (3, 1, 1, -3)]
def famLowO8 : List Z4 := [(-3, -1, 1, -3), (-3, 1, -3, 1), (-1, -3, 1, 3), (-1, 3, 3, 1), (1, -3, -3, -1), (1, 3, -1, -3), (3, -1, 3, -1), (3, 1, -1, 3)]
def famLowO9 : List Z4 := [(-3, -1, 1, -1), (-3, 1, -1, 1), (-1, -3, 1, 1), (-1, -1, 1, -3), (-1, -1, 1, 3), (-1, 1, -3, 1), (-1, 1, 3, 1), (-1, 3, 1, 1), (1, -3, -1, -1), (1, -1, -3, -1), (1, -1, 3, -1), (1, 1, -1, -3), (1, 1, -1, 3), (1, 3, -1, -1), (3, -1, 1, -1), (3, 1, -1, 1)]
def famLowO10 : List Z4 := [(-3, -1, 1, 3), (-3, -1, 3, -1), (-3, 1, -1, 3), (-3, 1, 3, 1), (-1, -3, 1, -3), (-1, -3, 3, 1), (-1, 3, -3, 1), (-1, 3, 1, 3), (1, -3, -1, -3), (1, -3, 3, -1), (1, 3, -3, -1), (1, 3, -1, 3), (3, -1, -3, -1), (3, -1, 1, -3), (3, 1, -3, 1), (3, 1, -1, -3)]
def famLowO11 : List Z4 := [(-3, -1, 3, 1), (-3, 1, 1, 3), (-1, -3, 3, -1), (-1, 3, -1, 3), (1, -3, 1, -3), (1, 3, -3, 1), (3, -1, -1, -3), (3, 1, -3, -1)]
def famLowO12 : List Z4 := [(-1, -1, -1, -1), (-1, -1, -1, 1), (-1, 1, -1, -1), (-1, 1, 1, -1), (1, -1, -1, 1), (1, -1, 1, 1), (1, 1, 1, -1), (1, 1, 1, 1)]
def famLowTab : List (List Z4 × (Int × Int × Int × Int)) :=
  [(famLowO0, (0, 0, 4, 0)),
   (famLowO1, (0, 6, 0, 0)),
   (famLowO2, (3, 0, 0, 0)),
   (famLowO3, (1, -2, 0, 0)),
   (famLowO4, (2, 6, 36, -16)),
   (famLowO5, (0, 15, -30, 0)),
   (famLowO6, (0, 5, -20, 20)),
   (famLowO7, (2, -10, 16, -8)),
   (famLowO8, (4, -2, -24, 24)),
   (famLowO9, (11, -16, 10, -20)),
   (famLowO10, (0, 3, -6, 0)),
   (famLowO11, (4, -16, 16, 0)),
   (famLowO12, (22, 0, 44, 0))]
def famLowVals : List (Int × Int × Int × Int) :=
  [(0, 0, 4, 0), (0, 6, 0, 0), (3, 0, 0, 0), (1, -2, 0, 0), (2, 6, 36, -16), (0, 15, -30, 0), (0, 5, -20, 20), (2, -10, 16, -8), (4, -2, -24, 24), (11, -16, 10, -20), (0, 3, -6, 0), (4, -16, 16, 0), (22, 0, 44, 0), (0, 0, 0, 0)]

def famHighO0 : List Z4 := [(-3, -3, -3, -1), (-3, -3, -3, 1), (-3, -1, -3, -3), (-3, 1, -3, -3), (-3, 3, -1, -3), (-3, 3, 1, -3), (-1, -3, -3, 3), (-1, 3, 3, -3), (1, -3, -3, 3), (1, 3, 3, -3), (3, -3, -1, 3), (3, -3, 1, 3), (3, -1, 3, 3), (3, 1, 3, 3), (3, 3, 3, -1), (3, 3, 3, 1)]
def famHighO1 : List Z4 := [(-3, -3, -1, -3), (-3, -3, -1, 3), (-3, -1, -3, 3), (-3, 1, 3, -3), (-3, 3, -3, -1), (-3, 3, 3, -1), (-1, -3, -3, -3), (-1, 3, -3, -3), (1, -3, 3, 3), (1, 3, 3, 3), (3, -3, -3, 1), (3, -3, 3, 1), (3, -1, -3, 3), (3, 1, 3, -3), (3, 3, 1, -3), (3, 3, 1, 3)]
def famHighO2 : List Z4 := [(-3, -3, -1, -1), (-3, -3, -1, 1), (-3, 3, -1, -1), (-3, 3, 1, -1), (-1, -1, -3, -3), (-1, -1, -3, 3), (-1, 1, -3, -3), (-1, 1, 3, -3), (1, -1, -3, 3), (1, -1, 3, 3), (1, 1, 3, -3), (1, 1, 3, 3), (3, -3, -1, 1), (3, -3, 1, 1), (3, 3, 1, -1), (3, 3, 1, 1)]
def famHighO3 : List Z4 := [(-3, -1, -3, -1), (-3, 1, -1, -3), (-1, -3, -3, 1), (-1, 3, 1, -3), (1, -3, -1, 3), (1, 3, 3, -1), (3, -1, 1, 3), (3, 1, 3, 1)]
def famHighO4 : List Z4 := [(-3, -1, -3, 1), (-3, -1, -1, -3), (-3, 1, -3, -1), (-3, 1, 1, -3), (-1, -3, -3, -1), (-1, -3, -1, 3), (-1, 3, -1, -3), (-1, 3, 3, -1), (1, -3, -3, 1), (1, -3, 1, 3), (1, 3, 1, -3), (1, 3, 3, 1), (3, -1, -1, 3), (3, -1, 3, 1), (3, 1, 1, 3), (3, 1, 3, -1)]
def famHighO5 : List Z4 := [(-3, -1, -1, -1), (-3, 1, -1, -1), (-1, -3, -1, 1), (-1, -1, -3, -1), (-1, -1, -3, 1), (-1, 1, -1, -3), (-1, 1, 1, -3), (-1, 3, 1, -1), (1, -3, -1, 1), (1, -1, -1, 3), (1, -1, 1, 3), (1, 1, 3, -1), (1, 1, 3, 1), (1, 3, 1, -1), (3, -1, 1, 1), (3, 1, 1, 1)]
def famHighO6 : List Z4 := [(-3, -1, -1, 1), (-3, 1, 1, -1), (-1, -3, -1, -1), (-1, -1, -1, -3), (-1, -1, -1, 3), (-1, 1, -3, -1), (-1, 1, 3, -1), (-1, 3, -1, -1), (1, -3, 1, 1), (1, -1, -3, 1), (1, -1, 3, 1), (1, 1, 1, -3), (1, 1, 1, 3), (1, 3, 1, 1), (3, -1, -1, 1), (3, 1, 1, -1)]
def famHighO7 : List Z4 := [(-3, -1, 1, -1), (-3, 1, -1, 1), (-1, -3, 1, 1), (-1, -1, 1, -3), (-1, -1, 1, 3), (-1, 1, -3, 1), (-1, 1, 3, 1), (-1, 3, 1, 1), (1, -3, -1, -1), (1, -1, -3, -1), (1, -1, 3, -1), (1, 1, -1, -3), (1, 1, -1, 3), (1, 3, -1, -1), (3, -1, 1, -1), (3, 1, -1, 1)]
def famHighO8 : List Z4 := [(-1, -1, -1, -1), (-1, -1, -1, 1), (-1, 1, -1, -1), (-1, 1, 1, -1), (1, -1, -1, 1), (1, -1, 1, 1), (1, 1, 1, -1), (1, 1, 1, 1)]
def famHighTab : List (List Z4 × (Int × Int × Int × Int)) :=
  [(famHighO0, (4, -2, -4, 12)),
   (famHighO1, (4, -12, 12, -4)),
   (famHighO2, (0, 30, -60, 20)),
   (famHighO3, (-20, 72, 0, -32)),
   (famHighO4, (2, -8, 8, 0)),
   (famHighO5, (6, -30, 48, -24)),
   (famHighO6, (2, -20, 32, 0)),
   (famHighO7, (16, -24, 0, -8)),
   (famHighO8, (16, 60, -72, 40))]
def famHighVals : List (Int × Int × Int × Int) :=
  [(4, -2, -4, 12), (4, -12, 12, -4), (0, 30, -60, 20), (-20, 72, 0, -32), (2, -8, 8, 0), (6, -30, 48, -24), (2, -20, 32, 0), (16, -24, 0, -8), (16, 60, -72, 40), (0, 0, 0, 0)]

theorem famLow_tables : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
    cellC4 grid3 (pick famLowTab) k a b = sc8 (tab3C k a b) := by decide +kernel

theorem famHigh_tables : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
    cellC4 grid3 (pick famHighTab) k a b = sc8 (tab3C k a b) := by decide +kernel

theorem famLow_values : ∀ z ∈ grid3, pick famLowTab z ∈ famLowVals := by decide +kernel

theorem famHigh_values : ∀ z ∈ grid3, pick famHighTab z ∈ famHighVals := by decide +kernel

/-- A product of three linear forms in `d, p`, written on the atoms. -/
theorem lin3 (a1 b1 a2 b2 a3 b3 d p : Int) :
    (a1*d + b1*p) * (a2*d + b2*p) * (a3*d + b3*p) =
      ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p)
        (a1*a2*a3, a1*a2*b3 + a1*b2*a3 + b1*a2*a3, a1*b2*b3 + b1*a2*b3 + b1*b2*a3, b1*b2*b3) := by
  simp only [ev4, Int.add_mul, Int.mul_add]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

theorem fact3 (a1 b1 a2 b2 a3 b3 d p : Int) (h1 : 0 ≤ a1*d + b1*p) (h2 : 0 ≤ a2*d + b2*p)
    (h3 : 0 ≤ a3*d + b3*p) :
    0 ≤ ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p)
        (a1*a2*a3, a1*a2*b3 + a1*b2*a3 + b1*a2*a3, a1*b2*b3 + b1*a2*b3 + b1*b2*a3, b1*b2*b3) :=
  lin3 a1 b1 a2 b2 a3 b3 d p ▸ Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

/-- Every weight of `famLow` is nonnegative when `0 ≤ p` and `2p ≤ d`: each is a
    nonnegative combination of the ten products of `d, p, d - 2p`. -/
theorem famLow_nonneg (d p : Int) (hp : 0 ≤ p) (h : 2 * p ≤ d) :
    ∀ z ∈ grid3, 0 ≤ ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p) (pick famLowTab z) := by
  intro z hz
  have hv := famLow_values z hz
  have hy : 0 ≤ 1*d + (-2)*p := by omega
  have hP : 0 ≤ 0*d + 1*p := by omega
  have hD : 0 ≤ 1*d + 0*p := by omega
  have f1 := fact3 _ _ _ _ _ _ d p hD hD hD
  have f2 := fact3 _ _ _ _ _ _ d p hD hD hy
  have f3 := fact3 _ _ _ _ _ _ d p hD hy hy
  have f4 := fact3 _ _ _ _ _ _ d p hy hy hy
  have f5 := fact3 _ _ _ _ _ _ d p hD hD hP
  have f6 := fact3 _ _ _ _ _ _ d p hD hP hP
  have f7 := fact3 _ _ _ _ _ _ d p hP hP hP
  have f8 := fact3 _ _ _ _ _ _ d p hD hy hP
  have f9 := fact3 _ _ _ _ _ _ d p hy hy hP
  have f10 := fact3 _ _ _ _ _ _ d p hy hP hP
  generalize pick famLowTab z = c at hv
  simp only [famLowVals, List.mem_cons, List.not_mem_nil, or_false] at hv
  generalize d*d*d = U at *
  generalize d*d*p = V at *
  generalize d*p*p = W at *
  generalize p*p*p = Q at *
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [ev4] at * <;> omega

/-- Under the three-run cap, `p ≤ d`. -/
theorem le_of_cap (d p : Int) (hd : 0 < d) (hp : 0 ≤ p)
    (hcap : p*p*p + 3*(d*d*p) ≤ 2*(d*d*d)) : p ≤ d := by
  refine Int.not_lt.mp ?_
  intro hlt
  have hdd : 0 < d*d := Int.mul_pos hd hd
  have h1 : d*d*d < d*d*p := Int.mul_lt_mul_of_pos_left hlt hdd
  have e0 : d*d < d*p := Int.mul_lt_mul_of_pos_left hlt hd
  have e1 : d*p ≤ p*p := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) hp
  have h2 : d*d*p ≤ p*p*p := Int.mul_le_mul_of_nonneg_right (by omega) hp
  have hU : 0 < d*d*d := Int.mul_pos hdd hd
  omega

/-- Every weight of `famHigh` is nonnegative when `d ≤ 2p` and the three-run cap holds:
    each is a nonnegative combination of the cap and the ten products of
    `d, d - p, 2p - d`. -/
theorem famHigh_nonneg (d p : Int) (hd : 0 < d) (hp : 0 ≤ p) (h : d ≤ 2 * p)
    (hcap : p*p*p + 3*(d*d*p) ≤ 2*(d*d*d)) :
    ∀ z ∈ grid3, 0 ≤ ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p) (pick famHighTab z) := by
  intro z hz
  have hv := famHigh_values z hz
  have hle := le_of_cap d p hd hp hcap
  have hx : 0 ≤ (-1)*d + 2*p := by omega
  have hq : 0 ≤ 1*d + (-1)*p := by omega
  have hD : 0 ≤ 1*d + 0*p := by omega
  have f1 := fact3 _ _ _ _ _ _ d p hD hD hD
  have f2 := fact3 _ _ _ _ _ _ d p hD hD hx
  have f3 := fact3 _ _ _ _ _ _ d p hD hx hx
  have f4 := fact3 _ _ _ _ _ _ d p hx hx hx
  have f5 := fact3 _ _ _ _ _ _ d p hD hD hq
  have f6 := fact3 _ _ _ _ _ _ d p hD hq hq
  have f7 := fact3 _ _ _ _ _ _ d p hq hq hq
  have f8 := fact3 _ _ _ _ _ _ d p hD hx hq
  have f9 := fact3 _ _ _ _ _ _ d p hx hx hq
  have f10 := fact3 _ _ _ _ _ _ d p hx hq hq
  generalize pick famHighTab z = c at hv
  simp only [famHighVals, List.mem_cons, List.not_mem_nil, or_false] at hv
  generalize d*d*d = U at *
  generalize d*d*p = V at *
  generalize d*p*p = W at *
  generalize p*p*p = Q at *
  rcases hv with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [ev4] at * <;> omega

/-- Sufficiency at three runs: under the cap, an explicit nonnegative joint of the four
    three-run tallies reproduces eight times every pair table. -/
theorem three_run_joint (d p : Int) (hd : 0 < d) (hp : 0 ≤ p)
    (hcap : p*p*p + 3*(d*d*p) ≤ 2*(d*d*d)) :
    ∃ w : Z4 → Int, (∀ z ∈ grid3, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
        cell grid3 w k a b = 8 * tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k a b := by
  by_cases h : 2 * p ≤ d
  · refine ⟨fun z => ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p) (pick famLowTab z),
      famLow_nonneg d p hp h, ?_⟩
    intro k hk a ha b hb
    rw [cell_lin4, famLow_tables k hk a ha b hb, ev4_sc8]; rfl
  · refine ⟨fun z => ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p) (pick famHighTab z),
      famHigh_nonneg d p hd hp (by omega) hcap, ?_⟩
    intro k hk a ha b hb
    rw [cell_lin4, famHigh_tables k hk a ha b hb, ev4_sc8]; rfl

/-- Necessity at scale eight (gluing does not depend on the scale). -/
theorem three_run_cap_scaled (U V W Q : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid3, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3, cell grid3 w k a b = 8 * tab3 U V W Q k a b) :
    3 * V + Q ≤ 2 * U := by
  have h0 := pairing_nonneg vals3 K3 grid3 w hw
    (fun z hz => (three_run_form z hz) ▸ three_run_pointwise z hz)
  rw [pairing_tables vals3 K3 grid3 w (fun k a b => 8 * tab3 U V W Q k a b) hc] at h0
  simp [ctxs, vals3, K3, sgn, tab3, tab3C, ev4] at h0
  omega

/-- The three-run rung: for `0 ≤ p`, `0 < d`, the three-run tallies of the isotropic report
    at `c = p/d` glue iff `p³ + 3pd² ≤ 2d³`, that is `c³ + 3c ≤ 2`. -/
theorem three_run_iff (d p : Int) (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ w : Z4 → Int, (∀ z ∈ grid3, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
        cell grid3 w k a b = 8 * tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k a b)
      ↔ p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by
  constructor
  · rintro ⟨w, hw, hc⟩
    have := three_run_cap_scaled _ _ _ _ w hw hc
    omega
  · exact three_run_joint d p hd hp

/-! ## Every number of runs: the cap `2p² < d²`

For `n` runs the single-run outcomes are a list of pairs `(a, b) ∈ {±1}²`; its weight is the
product of the single-run table `d + s a b p`; its tallies are the two sums. The `n`-run pair
table `tabN` is the image of these weights. Three second moments carry the argument:
`R = Σ w·T_A²` (also `Σ w·T_B²`) and `P_s = Σ w·T_A T_B` satisfy `d P_s = s p R`, and `R > 0`.
A positive joint of the four tallies with these tables pays the sum of two squares
`(d A0 - p(B0 + B1))² + (d A1 - p(B0 - B1))²`, whose pairing with the tables is
`2 R (d² - 2p²)`. Since `d² = 2p²` has no integer solution with `d ≠ 0`, `2p² < d²`. -/

def pairs : List (Int × Int) := [(-1, -1), (-1, 1), (1, -1), (1, 1)]

def seqs : Nat → List (List (Int × Int))
  | 0 => [[]]
  | n + 1 => pairs.flatMap fun ab => (seqs n).map (ab :: ·)

def wt (d p s : Int) : List (Int × Int) → Int
  | [] => 1
  | ab :: q => run1 d p s ab.1 ab.2 * wt d p s q

def ta : List (Int × Int) → Int
  | [] => 0
  | ab :: q => ab.1 + ta q

def tb : List (Int × Int) → Int
  | [] => 0
  | ab :: q => ab.2 + tb q

/-- `k` consecutive integers from `lo`. -/
def ints (lo : Int) : Nat → List Int
  | 0 => []
  | k + 1 => lo :: ints (lo + 1) k

def vsN (n : Nat) : List Int := ints (-(n : Int)) (2 * n + 1)

def tabN (n : Nat) (d p : Int) (k : Nat × Nat × Int) (A B : Int) : Int :=
  ((seqs n).map fun q => wt d p k.2.2 q * if ta q = A ∧ tb q = B then 1 else 0).sum

def mom (n : Nat) (d p s : Int) (f : List (Int × Int) → Int) : Int :=
  ((seqs n).map fun q => wt d p s q * f q).sum

theorem sum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mom_succ (n : Nat) (d p s : Int) (f : List (Int × Int) → Int) :
    mom (n + 1) d p s f =
      (pairs.map fun ab => run1 d p s ab.1 ab.2 * mom n d p s (fun q => f (ab :: q))).sum := by
  simp only [mom, seqs, sum_flatMap, List.map_map]
  apply sum_congr
  intro ab _
  rw [← sum_map_mul_left]
  apply sum_congr
  intro q _
  simp only [Function.comp, wt, Int.mul_assoc]

theorem mom_congr (n : Nat) (d p s : Int) (f g : List (Int × Int) → Int)
    (h : ∀ q, f q = g q) : mom n d p s f = mom n d p s g := by
  simp only [mom]; apply sum_congr; intro q _; rw [h q]

theorem mom_add (n : Nat) (d p s : Int) (f g : List (Int × Int) → Int) :
    mom n d p s (fun q => f q + g q) = mom n d p s f + mom n d p s g := by
  simp only [mom, Int.mul_add, sum_map_add]

theorem mom_mul (n : Nat) (d p s c : Int) (f : List (Int × Int) → Int) :
    mom n d p s (fun q => c * f q) = c * mom n d p s f := by
  simp only [mom, ← sum_map_mul_left]
  apply sum_congr
  intro q _
  simp only [Int.mul_left_comm]

/-- Second moments of a shifted pair: `x y M + x·Σ w G + y·Σ w F + Σ w F G`. -/
theorem mom_shift (n : Nat) (d p s x y : Int) (F G : List (Int × Int) → Int) :
    mom n d p s (fun q => (x + F q) * (y + G q)) =
      x * y * mom n d p s (fun _ => 1) + x * mom n d p s G + y * mom n d p s F +
        mom n d p s (fun q => F q * G q) := by
  rw [mom_congr n d p s _ (fun q => (x * y) * 1 + (x * G q + (y * F q + F q * G q)))
    (fun q => by simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_comm (F q) y]; omega)]
  rw [mom_add, mom_add, mom_add, mom_mul, mom_mul, mom_mul]
  omega

abbrev MM (n : Nat) (d p s : Int) : Int := mom n d p s (fun _ => 1)
abbrev RA (n : Nat) (d p s : Int) : Int := mom n d p s (fun q => ta q * ta q)
abbrev RB (n : Nat) (d p s : Int) : Int := mom n d p s (fun q => tb q * tb q)
abbrev PP (n : Nat) (d p s : Int) : Int := mom n d p s (fun q => ta q * tb q)

theorem mm_succ (n : Nat) (d p s : Int) :
    MM (n + 1) d p s = d * MM n d p s + d * MM n d p s + d * MM n d p s + d * MM n d p s := by
  simp only [MM]
  rw [mom_succ]
  simp only [pairs, run1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  generalize mom n d p s (fun _ => 1) = M
  simp only [Int.add_mul, Int.mul_assoc, Int.neg_mul, Int.mul_neg, Int.mul_one,
    Int.neg_neg]
  omega

theorem ra_succ (n : Nat) (d p s : Int) :
    RA (n + 1) d p s = d * MM n d p s + d * MM n d p s + d * MM n d p s + d * MM n d p s +
      (d * RA n d p s + d * RA n d p s + d * RA n d p s + d * RA n d p s) := by
  simp only [RA, MM]
  rw [mom_succ]
  simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ta, mom_shift]
  generalize mom n d p s (fun _ => 1) = M
  generalize mom n d p s ta = S
  generalize mom n d p s (fun q => ta q * ta q) = R
  simp only [run1, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.neg_mul, Int.mul_neg, Int.one_mul,
    Int.mul_one, Int.neg_neg]
  omega

theorem rb_succ (n : Nat) (d p s : Int) :
    RB (n + 1) d p s = d * MM n d p s + d * MM n d p s + d * MM n d p s + d * MM n d p s +
      (d * RB n d p s + d * RB n d p s + d * RB n d p s + d * RB n d p s) := by
  simp only [RB, MM]
  rw [mom_succ]
  simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tb, mom_shift]
  generalize mom n d p s (fun _ => 1) = M
  generalize mom n d p s tb = S
  generalize mom n d p s (fun q => tb q * tb q) = R
  simp only [run1, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.neg_mul, Int.mul_neg, Int.one_mul,
    Int.mul_one, Int.neg_neg]
  omega

theorem pp_succ (n : Nat) (d p s : Int) :
    PP (n + 1) d p s = s * (p * MM n d p s) + s * (p * MM n d p s) + s * (p * MM n d p s) +
      s * (p * MM n d p s) + (d * PP n d p s + d * PP n d p s + d * PP n d p s + d * PP n d p s) := by
  simp only [PP, MM]
  rw [mom_succ]
  simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ta, tb, mom_shift]
  generalize mom n d p s (fun _ => 1) = M
  generalize mom n d p s ta = SA
  generalize mom n d p s tb = SB
  generalize mom n d p s (fun q => ta q * tb q) = P
  simp only [run1, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.neg_mul, Int.mul_neg, Int.one_mul,
    Int.mul_one, Int.neg_neg]
  omega

theorem mom_zero (d p s : Int) (f : List (Int × Int) → Int) : mom 0 d p s f = f [] := by
  simp [mom, seqs, wt]

/-- The total weight is positive. -/
theorem mm_pos (n : Nat) (d p s : Int) (hd : 0 < d) : 0 < MM n d p s := by
  induction n with
  | zero => simp [MM, mom_zero]
  | succ n ih =>
    rw [mm_succ]; have := Int.mul_pos hd ih; omega

/-- `T_A²` and `T_B²` have the same moment, which does not depend on the sign. -/
theorem ra_eq (n : Nat) (d p s : Int) : RA n d p s = RA n d p 1 ∧ RB n d p s = RA n d p 1 ∧
    MM n d p s = MM n d p 1 := by
  induction n with
  | zero => simp [RA, RB, MM, mom_zero, ta, tb]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [ra_succ, ra_succ, h1, h3]
    · rw [rb_succ, ra_succ, h2, h3]
    · rw [mm_succ, mm_succ, h3]

theorem ra_nonneg (n : Nat) (d p s : Int) (hd : 0 < d) : 0 ≤ RA n d p s := by
  induction n with
  | zero => simp [RA, mom_zero, ta]
  | succ n ih =>
    rw [ra_succ]
    have h1 := Int.mul_pos hd (mm_pos n d p s hd)
    have h2 := Int.mul_nonneg (Int.le_of_lt hd) ih
    omega

theorem ra_pos (n : Nat) (d p s : Int) (hd : 0 < d) (hn : 0 < n) : 0 < RA n d p s := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ra_succ]
    have h1 := Int.mul_pos hd (mm_pos n d p s hd)
    have h2 := Int.mul_nonneg (Int.le_of_lt hd) (ra_nonneg n d p s hd)
    omega

/-- The cross moment follows the square moment: `d·P_s = s·p·R`. -/
theorem pp_ra (n : Nat) (d p s : Int) : d * PP n d p s = s * (p * RA n d p s) := by
  induction n with
  | zero => simp [PP, RA, mom_zero, ta]
  | succ n ih =>
    rw [pp_succ, ra_succ]
    generalize MM n d p s = M at *
    generalize PP n d p s = P at *
    generalize RA n d p s = R at *
    have key : d * (d * P) = d * (s * (p * R)) := by rw [ih]
    simp only [Int.mul_add, Int.mul_left_comm] at key ⊢
    omega

/-! ### Tally values -/

theorem mem_ints (k : Nat) : ∀ (lo x : Int), x ∈ ints lo k ↔ lo ≤ x ∧ x < lo + k := by
  induction k with
  | zero => intro lo x; simp only [ints, List.not_mem_nil, false_iff]; intro h; omega
  | succ k ih =>
    intro lo x
    simp only [ints, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · intro h
      by_cases hx : x = lo
      · exact Or.inl hx
      · exact Or.inr ⟨by omega, by omega⟩

theorem ints_nodup (k : Nat) : ∀ lo : Int, (ints lo k).Nodup := by
  induction k with
  | zero => intro lo; exact List.nodup_nil
  | succ k ih =>
    intro lo
    rw [ints, List.nodup_cons]
    refine ⟨?_, ih (lo + 1)⟩
    intro h
    have := ((mem_ints k (lo + 1) lo).1 h).1
    omega

theorem mem_vsN (n : Nat) (x : Int) : x ∈ vsN n ↔ -(n : Int) ≤ x ∧ x ≤ n := by
  unfold vsN
  rw [mem_ints]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro h; exact ⟨by omega, by omega⟩

theorem vsN_nodup (n : Nat) : (vsN n).Nodup := ints_nodup _ _

theorem seqs_range (n : Nat) : ∀ q ∈ seqs n,
    (-(n : Int) ≤ ta q ∧ ta q ≤ n) ∧ (-(n : Int) ≤ tb q ∧ tb q ≤ n) := by
  induction n with
  | zero => intro q hq; simp [seqs] at hq; subst hq; simp [ta, tb]
  | succ n ih =>
    intro q hq
    simp only [seqs, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨ab, hab, q', hq', rfl⟩ := hq
    have := ih q' hq'
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp only [ta, tb] <;>
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ### Collapsing a sum over values -/

theorem sum_ite_zero (l : List Int) (x : Int) (hx : x ∉ l) (g : Int → Int) :
    (l.map fun a => if x = a then g a else 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [List.map_cons, List.sum_cons, if_neg hx.1, ih hx.2]; omega

theorem sum_ite (l : List Int) (hl : l.Nodup) (x : Int) (hx : x ∈ l) (g : Int → Int) :
    (l.map fun a => if x = a then g a else 0).sum = g x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, sum_ite_zero l x hl.1 g]; omega
    · rw [if_neg hxy, ih hl.2 (by simpa [hxy] using hx)]; omega

theorem sum_ite2 (l : List Int) (hl : l.Nodup) (x y : Int) (hx : x ∈ l) (hy : y ∈ l)
    (g : Int → Int → Int) :
    (l.map fun a => (l.map fun b => g a b * if x = a ∧ y = b then 1 else 0).sum).sum = g x y := by
  have : ∀ a b, (g a b * if x = a ∧ y = b then 1 else 0) =
      if x = a then (if y = b then g a b else 0) else 0 := by
    intro a b; by_cases h1 : x = a <;> by_cases h2 : y = b <;> simp [h1, h2]
  simp only [this]
  have e : ∀ a, (l.map fun b => if x = a then (if y = b then g a b else 0) else 0).sum =
      if x = a then (l.map fun b => if y = b then g a b else 0).sum else 0 := by
    intro a; by_cases h1 : x = a
    · simp [h1]
    · simp only [if_neg h1]; exact sum_map_zero l
  simp only [e]
  rw [sum_ite l hl x hx, sum_ite l hl y hy]

theorem sum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    (l1.map fun a => (l2.map fun q => f a q).sum).sum =
      (l2.map fun q => (l1.map fun a => f a q).sum).sum := by
  induction l1 with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_map_zero l2).symm
  | cons a l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← sum_map_add]

/-- A functional on a pair table, paired with the `n`-run table, is a moment. -/
theorem table_pairing (n : Nat) (d p : Int) (k : Nat × Nat × Int) (g : Int → Int → Int) :
    ((vsN n).map fun a => ((vsN n).map fun b => g a b * tabN n d p k a b).sum).sum =
      mom n d p k.2.2 (fun q => g (ta q) (tb q)) := by
  have e1 : ∀ a b, g a b * tabN n d p k a b =
      ((seqs n).map fun q => wt d p k.2.2 q * (g a b * if ta q = a ∧ tb q = b then 1 else 0)).sum := by
    intro a b
    unfold tabN
    rw [← sum_map_mul_left]
    apply sum_congr; intro q _; simp only [Int.mul_left_comm]
  simp only [e1]
  have e2 : ∀ a, ((vsN n).map fun b => ((seqs n).map fun q =>
      wt d p k.2.2 q * (g a b * if ta q = a ∧ tb q = b then 1 else 0)).sum).sum =
      ((seqs n).map fun q => ((vsN n).map fun b =>
      wt d p k.2.2 q * (g a b * if ta q = a ∧ tb q = b then 1 else 0)).sum).sum :=
    fun a => sum_swap _ _ _
  simp only [e2]
  rw [sum_swap]
  unfold mom
  apply sum_congr
  intro q hq
  have hr := seqs_range n q hq
  simp only [sum_map_mul_left]
  rw [sum_ite2 (vsN n) (vsN_nodup n) (ta q) (tb q) ((mem_vsN n _).2 hr.1) ((mem_vsN n _).2 hr.2)]

/-! ### The sum of two squares -/

def kx (d : Int) (k : Nat × Nat × Int) : Int := if k.2.1 = 2 then d * d else 0
def ky (p : Int) (k : Nat × Nat × Int) : Int := if k.1 = 0 then p * p + p * p else 0
def kz (d p : Int) (k : Nat × Nat × Int) : Int := -((d * p + d * p) * k.2.2)

/-- `(d A0 - p(B0 + B1))² + (d A1 - p(B0 - B1))²`, written on the four pair tables:
    `A0², A1²` are read in the contexts with `B0`, `B0², B1²` in the contexts with `A0`. -/
def KN (d p : Int) (k : Nat × Nat × Int) (a b : Int) : Int :=
  kx d k * (a * a) + ky p k * (b * b) + kz d p k * (a * b)

theorem grid_coord (vs : List Int) (z : Z4) (hz : z ∈ grid vs) (i : Nat) : coord i z ∈ vs := by
  simp only [grid, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨a0, h0, a1, h1, b0, h2, b1, h3, rfl⟩ := hz
  rcases i with _ | _ | _ | i <;> simp [coord] <;> assumption

theorem sum_sq_form (d p a0 a1 b0 b1 : Int) :
    (ctxs.map fun k => KN d p k (coord k.1 (a0, a1, b0, b1)) (coord k.2.1 (a0, a1, b0, b1))).sum =
      (d * a0 - p * (b0 + b1)) * (d * a0 - p * (b0 + b1)) +
        (d * a1 - p * (b0 - b1)) * (d * a1 - p * (b0 - b1)) := by
  simp only [ctxs, KN, kx, ky, kz, coord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [if_pos, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg,
    Int.add_zero]
  simp only [show (3:Nat) ≠ 2 by decide, show (1:Nat) ≠ 0 by decide,
    if_false]
  simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm,
    Int.mul_assoc]
  omega

theorem cellForm_KN (n : Nat) (d p : Int) (z : Z4) (hz : z ∈ grid (vsN n)) :
    0 ≤ cellForm (vsN n) (KN d p) z := by
  have e : cellForm (vsN n) (KN d p) z =
      (ctxs.map fun k => KN d p k (coord k.1 z) (coord k.2.1 z)).sum := by
    unfold cellForm
    apply sum_congr; intro k _
    unfold ind
    exact sum_ite2 (vsN n) (vsN_nodup n) _ _ (grid_coord _ z hz _) (grid_coord _ z hz _) _
  rw [e]
  obtain ⟨a0, a1, b0, b1⟩ := z
  rw [sum_sq_form]
  have := sq_self_nonneg (d * a0 - p * (b0 + b1))
  have := sq_self_nonneg (d * a1 - p * (b0 - b1))
  omega

theorem mom_KN (n : Nat) (d p : Int) (k : Nat × Nat × Int) :
    mom n d p k.2.2 (fun q => KN d p k (ta q) (tb q)) =
      kx d k * RA n d p k.2.2 + ky p k * RB n d p k.2.2 + kz d p k * PP n d p k.2.2 := by
  simp only [KN]
  rw [mom_add, mom_add, mom_mul, mom_mul, mom_mul]

/-! ### No rational square root of two -/

theorem sq_two_zero : ∀ m : Nat, ∀ d p : Int, d.natAbs ≤ m → d * d = p * p + p * p → d = 0 := by
  intro m
  induction m with
  | zero => intro d p hm _; omega
  | succ m ih =>
    intro d p hm h
    have hdk : d = d % 2 + (d / 2 + d / 2) := by omega
    have hpk : p = p % 2 + (p / 2 + p / 2) := by omega
    generalize d / 2 = k at hdk
    generalize p / 2 = j at hpk
    have hr : d % 2 = 0 ∨ d % 2 = 1 := by omega
    have hs : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases hr with hr | hr <;> rw [hr] at hdk
    · rcases hs with hs | hs <;> rw [hs] at hpk
      · subst hdk; subst hpk
        have h' : k * k = j * j + j * j := by
          simp only [Int.add_mul, Int.mul_add, Int.zero_add] at h; omega
        by_cases hk : k = 0
        · omega
        · have := ih k j (by omega) h'; omega
      · subst hdk; subst hpk
        simp only [Int.add_mul, Int.mul_add, Int.zero_add, Int.one_mul, Int.mul_one] at h; omega
    · subst hdk
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at h; omega

/-! ### The cap at every number of runs -/

/-- For every number of runs `n ≥ 1`: if the `n`-run tallies of the isotropic report at
    `c = p/d` glue (one nonnegative joint on `{-n, …, n}⁴` with the `n`-run pair tables),
    then `2p² < d²`, that is `|c| < 1/√2`. -/
theorem all_runs_cap (n : Nat) (hn : 0 < n) (d p : Int) (hd : 0 < d) (w : Z4 → Int)
    (hw : ∀ z ∈ grid (vsN n), 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vsN n, ∀ b ∈ vsN n, cell (grid (vsN n)) w k a b = tabN n d p k a b) :
    2 * (p * p) < d * d := by
  have h0 := pairing_nonneg (vsN n) (KN d p) (grid (vsN n)) w hw (cellForm_KN n d p)
  rw [pairing_tables (vsN n) (KN d p) (grid (vsN n)) w (tabN n d p) hc] at h0
  simp only [table_pairing, mom_KN] at h0
  obtain ⟨ra1, rb1, _⟩ := ra_eq n d p (-1)
  obtain ⟨_, rb2, _⟩ := ra_eq n d p 1
  simp only [ctxs, kx, ky, kz, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
  simp only [show (3:Nat) ≠ 2 by decide, show (1:Nat) ≠ 0 by decide,
    if_true, if_false, ra1, rb1, rb2] at h0
  have hP1 := pp_ra n d p 1
  have hP2 := pp_ra n d p (-1)
  rw [ra1] at hP2
  have hR := ra_pos n d p 1 hd (by omega)
  generalize RA n d p 1 = R at *
  generalize PP n d p 1 = P1 at *
  generalize PP n d p (-1) = P2 at *
  -- d · (pairing) = 2 d R (d² - 2p²)
  have hm := Int.mul_nonneg (Int.le_of_lt hd) h0
  have k1 := congrArg (fun x => d * (p * x)) hP1
  have k2 := congrArg (fun x => d * (p * x)) hP2
  have hdR : 0 < d * R := Int.mul_pos hd hR
  have key : 0 ≤ (d * R + d * R) * (d * d - (p * p + p * p)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg,
      Int.mul_one, Int.neg_neg, Int.mul_comm, Int.mul_left_comm,
      Int.add_zero] at k1 k2 hm ⊢
    omega
  have hle : p * p + p * p ≤ d * d := by
    have h2 : 0 < d * R + d * R := by omega
    rcases Int.lt_or_le (d * d) (p * p + p * p) with hlt | hge
    · have hneg : (d * R + d * R) * (d * d - (p * p + p * p)) < 0 :=
        Int.mul_neg_of_pos_of_neg h2 (by omega)
      omega
    · exact hge
  have hne : d * d ≠ p * p + p * p := by
    intro heq
    have := sq_two_zero d.natAbs d p (Nat.le_refl _) heq
    omega
  omega

/-- `N ≥ 1` is needed in `all_runs_cap`: at zero runs the only assignment is `(0, 0, 0, 0)`,
    every table is `1` there, and the tallies glue at every `c = p/d`, `c = 1` included. -/
theorem zero_runs_glue (d p : Int) : ∃ w : Z4 → Int, (∀ z ∈ grid (vsN 0), 0 ≤ w z) ∧
    ∀ k ∈ ctxs, ∀ a ∈ vsN 0, ∀ b ∈ vsN 0, cell (grid (vsN 0)) w k a b = tabN 0 d p k a b := by
  have h : ∀ k ∈ ctxs, ∀ a ∈ vsN 0, ∀ b ∈ vsN 0,
      cell (grid (vsN 0)) (fun _ => 1) k a b = tabN 0 0 0 k a b := by decide
  exact ⟨fun _ => 1, by decide, fun k hk a ha b hb => (h k hk a ha b hb).trans rfl⟩

theorem tabN_two (d p : Int) : ∀ k ∈ ctxs, ∀ A ∈ vals2, ∀ B ∈ vals2,
    16 * tabN 2 d p k A B = tab2 (d*d) (p*p) (p*d) k A B := by
  intro k hk A hA B hB
  rw [tab2_conv d p k hk A hA B hB]
  simp only [ctxs, vals2, List.mem_cons, List.not_mem_nil, or_false] at hk hA hB
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl <;>
    simp [tabN, seqs, pairs, wt, ta, tb, conv2, run1] <;> omega

theorem tabN_three (d p : Int) : ∀ k ∈ ctxs, ∀ A ∈ vals3, ∀ B ∈ vals3,
    tabN 3 d p k A B = tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k A B := by
  intro k hk A hA B hB
  rw [tab3_conv d p k hk A hA B hB]
  simp only [ctxs, vals3, List.mem_cons, List.not_mem_nil, or_false] at hk hA hB
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl | rfl <;>
    simp [tabN, seqs, pairs, wt, ta, tb, conv3, run1] <;>
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

/-! ## The two- and three-run rungs in the form of `all_runs_cap`

A tally of `n` outcomes `±1` has the parity of `n`, so `tabN n` is `0` on every cell with a
wrong-parity value (`tabN_parity`). A nonnegative joint whose cells are `0` there puts no
weight on an assignment with a wrong-parity coordinate, so it lives on the right-parity grid;
conversely a joint on that grid extends by zero (`glue_parity`). With `tabN_two`,
`tabN_three` and `tabN_scale` this turns both iffs into statements about the hypothesis of
`all_runs_cap`. -/

theorem seqs_parity (n : Nat) : ∀ q ∈ seqs n,
    (ta q + n) % 2 = 0 ∧ (tb q + n) % 2 = 0 := by
  induction n with
  | zero => intro q hq; simp [seqs] at hq; subst hq; simp [ta, tb]
  | succ n ih =>
    intro q hq
    simp only [seqs, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨ab, hab, q', hq', rfl⟩ := hq
    obtain ⟨h1, h2⟩ := ih q' hq'
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp only [ta, tb] <;>
      exact ⟨by omega, by omega⟩

/-- The `n`-run table is `0` on every cell with a value of the wrong parity. -/
theorem tabN_parity (n : Nat) (d p : Int) (k : Nat × Nat × Int) (A B : Int)
    (h : (A + n) % 2 ≠ 0 ∨ (B + n) % 2 ≠ 0) : tabN n d p k A B = 0 := by
  unfold tabN
  refine (sum_congr (seqs n) _ (fun _ => 0) ?_).trans (sum_map_zero _)
  intro q hq
  obtain ⟨h1, h2⟩ := seqs_parity n q hq
  have hne : ¬ (ta q = A ∧ tb q = B) := by
    intro ⟨e1, e2⟩
    subst e1; subst e2
    omega
  rw [if_neg hne, Int.mul_zero]

theorem seqs_length (n : Nat) : ∀ q ∈ seqs n, q.length = n := by
  induction n with
  | zero => intro q hq; simp [seqs] at hq; subst hq; rfl
  | succ n ih =>
    intro q hq
    simp only [seqs, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨ab, _, q', hq', rfl⟩ := hq
    simp [ih q' hq']

theorem wt_scale (m d p s : Int) (q : List (Int × Int)) :
    wt (m * d) (m * p) s q = m ^ q.length * wt d p s q := by
  induction q with
  | nil => simp [wt]
  | cons ab q ih =>
    simp only [wt, run1, ih, List.length_cons, Int.pow_succ]
    generalize m ^ q.length = M
    generalize wt d p s q = W
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]

/-- The `n`-run table is homogeneous of degree `n` in `(d, p)`. -/
theorem tabN_scale (n : Nat) (m d p : Int) (k : Nat × Nat × Int) (A B : Int) :
    tabN n (m * d) (m * p) k A B = m ^ n * tabN n d p k A B := by
  unfold tabN
  rw [← sum_map_mul_left]
  apply sum_congr
  intro q hq
  rw [wt_scale, seqs_length n q hq, Int.mul_assoc]

theorem term_le_sum {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    ∀ y ∈ l, f y ≤ (l.map f).sum := by
  induction l with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    intro y hy
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hr := sum_nonneg xs f (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy; omega

theorem sum_filter {α : Type} (l : List α) (P : α → Bool) (f : α → Int) :
    (l.map fun x => if P x = true then f x else 0).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases hP : P x <;> simp [hP, ih]

/-- All four coordinates of `z` lie in `vs`. -/
def onGrid (vs : List Int) (z : Z4) : Bool :=
  decide (coord 0 z ∈ vs) && decide (coord 1 z ∈ vs) && decide (coord 2 z ∈ vs) &&
    decide (coord 3 z ∈ vs)

/-- A nonnegative joint on `grid vb` whose tables vanish on the cells with a value outside
    `vs` puts no weight on an assignment with a coordinate outside `vs`. -/
theorem off_grid_zero (vb vs : List Int) (T : Nat × Nat × Int → Int → Int → Int)
    (hT : ∀ k ∈ ctxs, ∀ a ∈ vb, ∀ b ∈ vb, (a ∉ vs ∨ b ∉ vs) → T k a b = 0)
    (w : Z4 → Int) (hw : ∀ z ∈ grid vb, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vb, ∀ b ∈ vb, cell (grid vb) w k a b = T k a b)
    (z : Z4) (hz : z ∈ grid vb) (hoff : onGrid vs z = false) : w z = 0 := by
  have hle : ∀ k ∈ ctxs, w z ≤ T k (coord k.1 z) (coord k.2.1 z) := by
    intro k hk
    have hi : ∀ a b y, 0 ≤ ind k a b y := by
      intro a b y; unfold ind; split <;> decide
    have h1 := term_le_sum (grid vb) (fun y => w y * ind k (coord k.1 z) (coord k.2.1 z) y)
      (fun y hy => Int.mul_nonneg (hw y hy) (hi _ _ _)) z hz
    have h2 : ind k (coord k.1 z) (coord k.2.1 z) z = 1 := if_pos ⟨rfl, rfl⟩
    rw [h2, Int.mul_one] at h1
    rw [← hc k hk _ (grid_coord vb z hz _) _ (grid_coord vb z hz _)]
    exact h1
  have hz0 := hw z hz
  have T0 : ∀ k ∈ ctxs, (coord k.1 z ∉ vs ∨ coord k.2.1 z ∉ vs) → w z ≤ 0 := by
    intro k hk h
    have := hle k hk
    rw [hT k hk _ (grid_coord vb z hz _) _ (grid_coord vb z hz _) h] at this
    exact this
  have m02 : ((0 : Nat), (2 : Nat), (1 : Int)) ∈ ctxs := by decide
  have m03 : ((0 : Nat), (3 : Nat), (1 : Int)) ∈ ctxs := by decide
  have m12 : ((1 : Nat), (2 : Nat), (1 : Int)) ∈ ctxs := by decide
  by_cases c0 : coord 0 z ∈ vs
  · by_cases c1 : coord 1 z ∈ vs
    · by_cases c2 : coord 2 z ∈ vs
      · by_cases c3 : coord 3 z ∈ vs
        · simp [onGrid, c0, c1, c2, c3] at hoff
        · have := T0 _ m03 (Or.inr c3); omega
      · have := T0 _ m02 (Or.inr c2); omega
    · have := T0 _ m12 (Or.inl c1); omega
  · have := T0 _ m02 (Or.inl c0); omega

/-- If the tables `T` vanish on the cells with a value outside `vs`, gluing on `grid vb` is
    the same as gluing on `grid vs`: restrict one way, extend by zero the other. -/
theorem glue_parity (vb vs : List Int) (T : Nat × Nat × Int → Int → Int → Int)
    (hv : ∀ a ∈ vs, a ∈ vb)
    (hT : ∀ k ∈ ctxs, ∀ a ∈ vb, ∀ b ∈ vb, (a ∉ vs ∨ b ∉ vs) → T k a b = 0)
    (hf : (grid vb).filter (onGrid vs) = grid vs) :
    (∃ w : Z4 → Int, (∀ z ∈ grid vb, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vb, ∀ b ∈ vb, cell (grid vb) w k a b = T k a b) ↔
    (∃ w : Z4 → Int, (∀ z ∈ grid vs, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vs, ∀ b ∈ vs, cell (grid vs) w k a b = T k a b) := by
  have hsub : ∀ z ∈ grid vs, z ∈ grid vb := by
    intro z hz; rw [← hf] at hz; exact (List.mem_filter.1 hz).1
  have hon : ∀ z ∈ grid vs, onGrid vs z = true := by
    intro z hz; rw [← hf] at hz; exact (List.mem_filter.1 hz).2
  have hcell : ∀ (w : Z4 → Int), (∀ z ∈ grid vb, onGrid vs z = false → w z = 0) →
      ∀ k a b, cell (grid vb) w k a b = cell (grid vs) w k a b := by
    intro w h0 k a b
    unfold cell
    rw [← hf, ← sum_filter]
    apply sum_congr
    intro z hz
    cases hz' : onGrid vs z
    · rw [h0 z hz hz', Int.zero_mul]; rfl
    · rfl
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨w, fun z hz => hw z (hsub z hz), ?_⟩
    intro k hk a ha b hb
    rw [← hcell w (fun z hz h => off_grid_zero vb vs T hT w hw hc z hz h) k a b]
    exact hc k hk a (hv a ha) b (hv b hb)
  · rintro ⟨w, hw, hc⟩
    refine ⟨fun z => if onGrid vs z = true then w z else 0, ?_, ?_⟩
    · intro z hz
      show 0 ≤ (if onGrid vs z = true then w z else 0)
      cases h : onGrid vs z
      · exact Int.le_refl 0
      · have : z ∈ grid vs := by rw [← hf]; exact List.mem_filter.2 ⟨hz, h⟩
        exact hw z this
    · intro k hk a ha b hb
      rw [hcell _ (fun z _ h => by simp [h])]
      have e : cell (grid vs) (fun z => if onGrid vs z = true then w z else 0) k a b =
          cell (grid vs) w k a b := by
        unfold cell; apply sum_congr; intro z hz
        show (if onGrid vs z = true then w z else 0) * ind k a b z = w z * ind k a b z
        rw [if_pos (hon z hz)]
      rw [e]
      by_cases ha' : a ∈ vs
      · by_cases hb' : b ∈ vs
        · exact hc k hk a ha' b hb'
        · rw [hT k hk a ha b hb (Or.inr hb')]
          unfold cell
          refine (sum_congr _ _ (fun _ => 0) ?_).trans (sum_map_zero _)
          intro z hz
          have hne : ¬ (coord k.1 z = a ∧ coord k.2.1 z = b) := by
            intro ⟨_, e2⟩; exact hb' (e2 ▸ grid_coord vs z hz _)
          simp only [ind, if_neg hne, Int.mul_zero]
      · rw [hT k hk a ha b hb (Or.inl ha')]
        unfold cell
        refine (sum_congr _ _ (fun _ => 0) ?_).trans (sum_map_zero _)
        intro z hz
        have hne : ¬ (coord k.1 z = a ∧ coord k.2.1 z = b) := by
          intro ⟨e1, _⟩; exact ha' (e1 ▸ grid_coord vs z hz _)
        simp only [ind, if_neg hne, Int.mul_zero]

/-- The two-run rung in the form of `all_runs_cap`: for `0 ≤ p`, `0 < d`, one nonnegative
    joint on `{-2, …, 2}⁴` with the two-run tables `tabN 2` at `(4d, 4p)` (the report
    `c = p/d` at the scale `256 d²` of `tab2`) exists iff `p² + 4pd ≤ 3d²`. -/
theorem two_run_iff_tabN (d p : Int) (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ w : Z4 → Int, (∀ z ∈ grid (vsN 2), 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vsN 2, ∀ b ∈ vsN 2,
        cell (grid (vsN 2)) w k a b = tabN 2 (4 * d) (4 * p) k a b)
      ↔ p*p + 4*(p*d) ≤ 3*(d*d) := by
  have hodd : ∀ x ∈ vsN 2, x ∉ vals2 → (x + ((2 : Nat) : Int)) % 2 ≠ 0 := by decide
  refine (glue_parity (vsN 2) vals2 (tabN 2 (4 * d) (4 * p)) (by decide) ?_
    (by decide +kernel)).trans ?_
  · intro k _ a ha b hb h
    apply tabN_parity
    rcases h with h | h
    · exact Or.inl (hodd a ha h)
    · exact Or.inr (hodd b hb h)
  · have e : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2,
        tabN 2 (4 * d) (4 * p) k a b = tab2 (d*d) (p*p) (p*d) k a b := by
      intro k hk a ha b hb
      rw [tabN_scale, ← tabN_two d p k hk a ha b hb]; rfl
    refine Iff.trans ?_ (two_run_iff d p hd hp)
    constructor
    · rintro ⟨w, hw, hc⟩
      exact ⟨w, hw, fun k hk a ha b hb => (hc k hk a ha b hb).trans (e k hk a ha b hb)⟩
    · rintro ⟨w, hw, hc⟩
      exact ⟨w, hw, fun k hk a ha b hb => (hc k hk a ha b hb).trans (e k hk a ha b hb).symm⟩

/-- The three-run rung in the form of `all_runs_cap`: for `0 ≤ p`, `0 < d`, one nonnegative
    joint on `{-3, …, 3}⁴` with the three-run tables `tabN 3` at `(2d, 2p)` (the report
    `c = p/d` at the scale `8·64 d³` of `8·tab3`) exists iff `p³ + 3pd² ≤ 2d³`. -/
theorem three_run_iff_tabN (d p : Int) (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ w : Z4 → Int, (∀ z ∈ grid (vsN 3), 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vsN 3, ∀ b ∈ vsN 3,
        cell (grid (vsN 3)) w k a b = tabN 3 (2 * d) (2 * p) k a b)
      ↔ p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by
  have hodd : ∀ x ∈ vsN 3, x ∉ vals3 → (x + ((3 : Nat) : Int)) % 2 ≠ 0 := by decide
  refine (glue_parity (vsN 3) vals3 (tabN 3 (2 * d) (2 * p)) (by decide) ?_
    (by decide +kernel)).trans ?_
  · intro k _ a ha b hb h
    apply tabN_parity
    rcases h with h | h
    · exact Or.inl (hodd a ha h)
    · exact Or.inr (hodd b hb h)
  · have e : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
        tabN 3 (2 * d) (2 * p) k a b = 8 * tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k a b := by
      intro k hk a ha b hb
      rw [tabN_scale, tabN_three d p k hk a ha b hb]; rfl
    refine Iff.trans ?_ (three_run_iff d p hd hp)
    constructor
    · rintro ⟨w, hw, hc⟩
      exact ⟨w, hw, fun k hk a ha b hb => (hc k hk a ha b hb).trans (e k hk a ha b hb)⟩
    · rintro ⟨w, hw, hc⟩
      exact ⟨w, hw, fun k hk a ha b hb => (hc k hk a ha b hb).trans (e k hk a ha b hb).symm⟩

end WitnessedDifference.TallyLadder
