import Std

namespace ComputationReview.LaurentPrecision

/-- Coefficients at exponents strictly below the cut are visible. -/
def Agree (cut : Int) (x y : Int → Int) : Prop := ∀ i, i < cut → x i = y i

/-- A finite Laurent multiplier, stored in order from its lowest possible exponent. -/
def weightAt : List Int → Int → Int → Int
  | [], _, _ => 0
  | w :: ws, lo, e => if e = lo then w else weightAt ws (lo + 1) e

def multiply : List Int → Int → (Int → Int) → Int → Int
  | [], _, _, _ => 0
  | w :: ws, lo, x, j => w * x (j - lo) + multiply ws (lo + 1) x j

def spike (s i : Int) : Int := if i = s then 1 else 0

private theorem weight_below (ws : List Int) (lo e : Int) (h : e < lo) :
    weightAt ws lo e = 0 := by
  induction ws generalizing lo with
  | nil => rfl
  | cons w ws ih =>
    rw [weightAt, if_neg (by omega), ih (lo + 1) (by omega)]

theorem multiply_spike (ws : List Int) (lo s j : Int) :
    multiply ws lo (spike s) j = weightAt ws lo (j - s) := by
  induction ws generalizing lo with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : j - s = lo
    · simp [multiply, weightAt, spike, h, show j - lo = s by omega, ih,
            weight_below ws (lo + 1) lo (by omega)]
    · simp [multiply, weightAt, spike, h, show j - lo ≠ s by omega, ih]

private theorem multiply_zero (ws : List Int) (lo j : Int) :
    multiply ws lo (fun _ => 0) j = 0 := by
  induction ws generalizing lo with
  | nil => rfl
  | cons w ws ih => simp [multiply, ih]

def Preserves (ws : List Int) (lo input output : Int) : Prop :=
  ∀ x y, Agree input x y → Agree output (multiply ws lo x) (multiply ws lo y)

/-- The first hidden input coefficient detects every multiplier term below the threshold. -/
theorem preserves_iff (ws : List Int) (lo input output : Int) :
    Preserves ws lo input output ↔ ∀ e, e < output - input → weightAt ws lo e = 0 := by
  constructor
  · intro preserve e he
    have invisible : Agree input (spike input) (fun _ => 0) := by
      intro i hi
      simp [spike, show i ≠ input by omega]
    have read := preserve _ _ invisible (input + e) (by omega)
    simpa [multiply_spike, multiply_zero, show input + e - input = e by omega] using read
  · induction ws generalizing lo with
    | nil => intro _ _ _ _ _ _; rfl
    | cons w ws ih =>
      intro vanishes x y same j hj
      have tail : ∀ e, e < output - input → weightAt ws (lo + 1) e = 0 := by
        intro e he
        by_cases atLo : e = lo
        · exact weight_below ws _ _ (by omega)
        · simpa [weightAt, atLo] using vanishes e he
      have head : w * x (j - lo) = w * y (j - lo) := by
        by_cases visible : j - lo < input
        · rw [same _ visible]
        · have hw : w = 0 := by simpa [weightAt] using vanishes lo (by omega)
          simp [hw]
      simp only [multiply, head, ih (lo + 1) tail x y same j hj]

theorem pole_precision (r : Nat) (input output : Int) :
    Preserves [1] (-(r : Int)) input output ↔ output + (r : Int) ≤ input := by
  rw [preserves_iff]
  constructor
  · intro h
    by_cases enough : output + (r : Int) ≤ input
    · exact enough
    · have impossible := h (-(r : Int)) (by omega)
      simp [weightAt] at impossible
  · intro enough e he
    simp [weightAt, show e ≠ -(r : Int) by omega]

/-- Coefficients of (1-t) times a two-sided sequence; each row uses two inputs. -/
def clear (x : Int → Int) (i : Int) : Int := x i - x (i - 1)

private theorem constant_of_step (x : Int → Int) (step : ∀ i, x i = x (i - 1)) :
    ∀ i, x i = x 0 := by
  intro i
  cases i with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (step (Int.ofNat (n + 1))).trans (by simpa using ih)
  | negSucc n =>
    induction n with
    | zero => exact (step 0).symm
    | succ n ih => exact ((step (Int.negSucc n)).symm).trans ih

/-- Clearing by 1-t forgets exactly one additive constant on bilateral streams. -/
theorem clear_eq_iff_offset (x y : Int → Int) :
    (∀ i, clear x i = clear y i) ↔ ∃ c : Int, ∀ i, x i = y i + c := by
  constructor
  · intro h
    let d := fun i => x i - y i
    have step (i : Int) : d i = d (i - 1) := by
      have hi := h i
      dsimp [d, clear] at *
      omega
    exact ⟨d 0, fun i => by have hi := constant_of_step d step i; dsimp [d] at *; omega⟩
  · rintro ⟨c, h⟩ i
    simp only [clear, h]
    omega

theorem clear_and_anchor (x y : Int → Int) (anchor : Int) :
    ((∀ i, clear x i = clear y i) ∧ x anchor = y anchor) ↔ (∀ i, x i = y i) := by
  constructor
  · rintro ⟨same, atAnchor⟩
    obtain ⟨c, offset⟩ := (clear_eq_iff_offset x y).mp same
    have atPoint := offset anchor
    have hc : c = 0 := by omega
    simpa [hc] using offset
  · intro h
    exact ⟨fun i => by simp only [clear, h], h anchor⟩

/-- The positive and negative expansions both clear to the unit impulse. -/
theorem opposite_expansions :
    let pos := fun i : Int => if 0 ≤ i then (1 : Int) else 0
    let neg := fun i : Int => if i < 0 then (-1 : Int) else 0
    (∀ i, clear pos i = spike 0 i ∧ clear neg i = spike 0 i) ∧ pos 0 ≠ neg 0 := by
  dsimp only
  refine ⟨fun i => ?_, by decide⟩
  simp only [clear, spike]
  split <;> split <;> split <;> simp_all <;> omega

end ComputationReview.LaurentPrecision
