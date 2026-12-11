/-!
# Aleph.«1.2.0.0.15.CountingCost»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/CountingCost.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.15.CountingCost` is a filing address.
-/

/-!
# Counting Cost on a Declared Window (Slice S1)

Lean 4.33.0 core formalization (zero `placeholders`, zero `Classical.choice`) of the shared
integer presentation preamble (`iabs`, `Pres`, `cost`, `wcost`, `padd`, `pneg`, `psmul`)
and Slice S1 (`counting_cost_forced`, `counting_cost_forced_weighted`).

Bare counting with disjoint additivity forces an l1 cost on a declared window with declared weights.
-/

namespace WitnessedDifference.CountingCost

/-- Signed magnitude of a sector weight. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- A presentation on a declared window: one integer weight per sector,
    position in the list is the sector index. -/
abbrev Pres := List Int

/-- Counting cost on a declared window with unit declared weights. -/
def cost : Pres → Int
  | []      => 0
  | x :: xs => iabs x + cost xs

/-- Counting cost with declared sector weights. -/
def wcost : List Int → Pres → Int
  | [],      _       => 0
  | _,       []      => 0
  | w :: ws, x :: xs => w * iabs x + wcost ws xs

/-- Sector-wise addition of presentations on a common declared window. -/
def padd : Pres → Pres → Pres
  | [],      ys      => ys
  | xs,      []      => xs
  | x :: xs, y :: ys => (x + y) :: padd xs ys

/-- Sector-wise sign reversal of a presentation. -/
def pneg (u : Pres) : Pres := u.map (fun x => -x)

/-- Sector-wise integer scaling of a presentation. -/
def psmul (t : Int) (u : Pres) : Pres := u.map (fun x => t * x)

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  split <;> omega

theorem iabs_of_nonneg {x : Int} (hx : 0 ≤ x) : iabs x = x := by
  unfold iabs
  split <;> omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs
  split <;> split <;> omega

theorem cost_nonneg : ∀ u : Pres, 0 ≤ cost u
  | [] => by decide
  | x :: xs => by
    unfold cost
    have hx := iabs_nonneg x
    have hxs := cost_nonneg xs
    omega

private theorem single_sector_zero
    (C : Pres → Int)
    (hstep : ∀ x : Int, 0 ≤ x → C [x + 1] = C [x] + C [1]) :
    C [0] = 0 := by
  have h0 : (0 : Int) ≤ 0 := by decide
  have h := hstep 0 h0
  have h1 : (0 : Int) + 1 = 1 := by decide
  rw [h1] at h
  omega

private theorem single_sector_nat
    (C : Pres → Int)
    (hstep : ∀ x : Int, 0 ≤ x → C [x + 1] = C [x] + C [1])
    (hunit : C [1] = 1) :
    ∀ n : Nat, C [Int.ofNat n] = Int.ofNat n
  | 0 => single_sector_zero C hstep
  | n + 1 => by
    have ih := single_sector_nat C hstep hunit n
    have hn : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    have h := hstep (Int.ofNat n) hn
    have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [hcast, h, ih, hunit]

private theorem single_sector_int
    (C : Pres → Int)
    (hneg  : ∀ x : Int, C [-x] = C [x])
    (hstep : ∀ x : Int, 0 ≤ x → C [x + 1] = C [x] + C [1])
    (hunit : C [1] = 1)
    (x : Int) :
    C [x] = iabs x := by
  cases x with
  | ofNat n =>
    have h := single_sector_nat C hstep hunit n
    have hn : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    rw [h, iabs_of_nonneg hn]
  | negSucc n =>
    have hneg_x := hneg (Int.negSucc n)
    have hpos : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [hpos] at hneg_x
    have hnat := single_sector_nat C hstep hunit (n + 1)
    have habs : iabs (Int.negSucc n) = Int.ofNat (n + 1) := by
      unfold iabs
      split <;> omega
    omega

/-- Disjoint-support additivity, per-sector unit counting, sign symmetry and
    unit normalisation force the counting cost on a declared window. -/
theorem counting_cost_forced
    (C : Pres → Int)
    (hnil  : C [] = 0)
    (happ  : ∀ l₁ l₂ : Pres, C (l₁ ++ l₂) = C l₁ + C l₂)
    (hneg  : ∀ x : Int, C [-x] = C [x])
    (hstep : ∀ x : Int, 0 ≤ x → C [x + 1] = C [x] + C [1])
    (hunit : C [1] = 1) :
    ∀ l : Pres, C l = cost l
  | [] => by
    unfold cost
    exact hnil
  | x :: xs => by
    have hcons : C (x :: xs) = C [x] + C xs := happ [x] xs
    rw [hcons]
    have hx := single_sector_int C hneg hstep hunit x
    have hxs := counting_cost_forced C hnil happ hneg hstep hunit xs
    unfold cost
    omega

private theorem weighted_sector_zero
    (C : List Int → Pres → Int)
    (w : Int)
    (hstep : ∀ w x : Int, 0 ≤ x → C [w] [x + 1] = C [w] [x] + C [w] [1]) :
    C [w] [0] = 0 := by
  have h0 : (0 : Int) ≤ 0 := by decide
  have h := hstep w 0 h0
  have h1 : (0 : Int) + 1 = 1 := by decide
  rw [h1] at h
  omega

private theorem weighted_sector_nat
    (C : List Int → Pres → Int)
    (w : Int)
    (hstep : ∀ w x : Int, 0 ≤ x → C [w] [x + 1] = C [w] [x] + C [w] [1])
    (hwt : ∀ w : Int, C [w] [1] = w) :
    ∀ n : Nat, C [w] [Int.ofNat n] = w * Int.ofNat n
  | 0 => by
    have h0 : Int.ofNat 0 = (0 : Int) := rfl
    rw [h0, weighted_sector_zero C w hstep, Int.mul_zero]
  | n + 1 => by
    have ih := weighted_sector_nat C w hstep hwt n
    have hn : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    have h := hstep w (Int.ofNat n) hn
    have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [hcast, h, ih, hwt w, Int.mul_add, Int.mul_one]

private theorem weighted_sector_int
    (C : List Int → Pres → Int)
    (w : Int)
    (hneg  : ∀ w x : Int, C [w] [-x] = C [w] [x])
    (hstep : ∀ w x : Int, 0 ≤ x → C [w] [x + 1] = C [w] [x] + C [w] [1])
    (hwt : ∀ w : Int, C [w] [1] = w)
    (x : Int) :
    C [w] [x] = w * iabs x := by
  cases x with
  | ofNat n =>
    have h := weighted_sector_nat C w hstep hwt n
    have hn : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    rw [h, iabs_of_nonneg hn]
  | negSucc n =>
    have hneg_x := hneg w (Int.negSucc n)
    have hpos : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [hpos] at hneg_x
    have hnat := weighted_sector_nat C w hstep hwt (n + 1)
    have habs : iabs (Int.negSucc n) = Int.ofNat (n + 1) := by
      unfold iabs
      split <;> omega
    rw [habs]
    omega

/-- Declared sector weights give the weighted form on any declared window. -/
theorem counting_cost_forced_weighted
    (C : List Int → Pres → Int)
    (hnil_w : ∀ l : Pres, C [] l = 0)
    (hnil_l : ∀ w : List Int, C w [] = 0)
    (hcons  : ∀ w : Int, ∀ ws : List Int, ∀ x : Int, ∀ xs : Pres,
                C (w :: ws) (x :: xs) = C [w] [x] + C ws xs)
    (hneg   : ∀ w x : Int, C [w] [-x] = C [w] [x])
    (hstep  : ∀ w x : Int, 0 ≤ x → C [w] [x + 1] = C [w] [x] + C [w] [1])
    (hwt    : ∀ w : Int, C [w] [1] = w) :
    ∀ (w : List Int) (l : Pres), C w l = wcost w l
  | [], l => by
    unfold wcost
    exact hnil_w l
  | w :: ws, [] => by
    unfold wcost
    exact hnil_l (w :: ws)
  | w :: ws, x :: xs => by
    rw [hcons w ws x xs]
    have hx := weighted_sector_int C w hneg hstep hwt x
    have hxs := counting_cost_forced_weighted C hnil_w hnil_l hcons hneg hstep hwt ws xs
    unfold wcost
    omega

end WitnessedDifference.CountingCost
