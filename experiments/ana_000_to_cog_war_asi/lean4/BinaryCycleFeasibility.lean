import Init.Data.Rat.Lemmas

namespace BinaryCycleFeasibility

def Unit (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1

def InInterval (lo hi x : Rat) : Prop := lo ≤ x ∧ x ≤ hi

-- Given the two Bernoulli means a and b and the XOR mean c, these are the
-- numerators of twice each cell of the unique joint table.
def Pairable (a b c : Rat) : Prop :=
  0 ≤ a + b - c ∧ 0 ≤ a + c - b ∧ 0 ≤ b + c - a ∧ a + b + c ≤ 2

def cell (a b c : Rat) (x y : Bool) : Rat :=
  match x, y with
  | true, true => (a + b - c) / 2
  | true, false => (a + c - b) / 2
  | false, true => (b + c - a) / 2
  | false, false => (2 - (a + b + c)) / 2

private theorem half_nonnegative {x : Rat} (h : 0 ≤ x) : 0 ≤ x / 2 := by
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0 : Rat) < 2)
  simpa only [Rat.zero_mul, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)] using h

theorem cells_nonnegative (a b c : Rat) :
    Pairable a b c ↔ ∀ x y, 0 ≤ cell a b c x y := by
  constructor
  · rintro ⟨tt, tf, ft, ff⟩ x y
    cases x <;> cases y
    · exact half_nonnegative ((Rat.le_iff_sub_nonneg _ _).mp ff)
    · exact half_nonnegative ft
    · exact half_nonnegative tf
    · exact half_nonnegative tt
  · intro h
    have twice {x : Rat} (h : 0 ≤ x / 2) : 0 ≤ x := by
      have s := Rat.mul_le_mul_of_nonneg_right h (by decide : (0 : Rat) ≤ 2)
      simpa only [Rat.zero_mul, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)] using s
    exact ⟨twice (h true true), twice (h true false), twice (h false true),
      (Rat.le_iff_sub_nonneg _ _).mpr (twice (h false false))⟩

theorem cell_means (a b c : Rat) :
    cell a b c true false + cell a b c true true = a ∧
    cell a b c false false + cell a b c false true = 1 - a ∧
    cell a b c false true + cell a b c true true = b ∧
    cell a b c false true + cell a b c true false = c := by
  dsimp [cell]
  grind

def nextLo (lo hi b : Rat) : Rat := max 0 (max (lo - b) (b - hi))
def nextHi (lo hi b : Rat) : Rat := min 1 (min (hi + b) (2 - lo - b))

private theorem max_le {a b c : Rat} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  rw [Rat.max_def]
  split <;> grind

private theorem le_min {a b c : Rat} : a ≤ min b c ↔ a ≤ b ∧ a ≤ c := by
  rw [Rat.min_def]
  split <;> grind

private theorem le_max_left (a b : Rat) : a ≤ max a b :=
  (max_le.mp (Rat.le_refl (a := max a b))).1

private theorem le_max_right (a b : Rat) : b ≤ max a b :=
  (max_le.mp (Rat.le_refl (a := max a b))).2

theorem interval_step {lo hi b c : Rat} (hl : Unit lo) (hh : Unit hi)
    (ordered : lo ≤ hi) (hb : Unit b) :
    InInterval (nextLo lo hi b) (nextHi lo hi b) c ↔
      ∃ a, InInterval lo hi a ∧ Pairable a b c := by
  simp only [InInterval, nextLo, nextHi, max_le, le_min]
  obtain ⟨loPos, loUnit⟩ := hl
  obtain ⟨hiPos, hiUnit⟩ := hh
  obtain ⟨bPos, bUnit⟩ := hb
  constructor
  · rintro ⟨⟨cPos, fromLo, fromHi⟩, cUnit, fromSum, fromUpper⟩
    let a := max lo (max (b - c) (c - b))
    have aLo : lo ≤ a := le_max_left _ _
    have ab : b - c ≤ a := Rat.le_trans (le_max_left _ _) (le_max_right _ _)
    have ac : c - b ≤ a := Rat.le_trans (le_max_right _ _) (le_max_right _ _)
    have aHi : a ≤ hi := max_le.mpr ⟨ordered, max_le.mpr ⟨by grind, by grind⟩⟩
    have aSum : a ≤ b + c := max_le.mpr ⟨by grind, max_le.mpr ⟨by grind, by grind⟩⟩
    have aUpper : a ≤ 2 - b - c := max_le.mpr ⟨by grind, max_le.mpr ⟨by grind, by grind⟩⟩
    exact ⟨a, ⟨aLo, aHi⟩, by unfold Pairable; grind⟩
  · rintro ⟨a, ⟨low, high⟩, ⟨tt, tf, ft, ff⟩⟩
    grind

theorem interval_step_valid {lo hi b : Rat} (hl : Unit lo) (hh : Unit hi)
    (ordered : lo ≤ hi) (hb : Unit b) :
    Unit (nextLo lo hi b) ∧ Unit (nextHi lo hi b) ∧ nextLo lo hi b ≤ nextHi lo hi b := by
  obtain ⟨bPos, bUnit⟩ := hb
  obtain ⟨loPos, loUnit⟩ := hl
  let c := max (lo - b) (b - lo)
  have feasible : Pairable lo b c := by
    have first : lo - b ≤ c := le_max_left _ _
    have second : b - lo ≤ c := le_max_right _ _
    have below : c ≤ lo + b := max_le.mpr ⟨by grind, by grind⟩
    have above : c ≤ 2 - lo - b := max_le.mpr ⟨by grind, by grind⟩
    unfold Pairable
    grind
  have witness := (interval_step ⟨loPos, loUnit⟩ hh ordered ⟨bPos, bUnit⟩).mpr
    ⟨lo, ⟨Rat.le_refl, ordered⟩, feasible⟩
  have low : 0 ≤ nextLo lo hi b := le_max_left _ _
  have high : nextHi lo hi b ≤ 1 := (le_min.mp (Rat.le_refl (a := nextHi lo hi b))).1
  have bridge := Rat.le_trans witness.1 witness.2
  exact ⟨⟨low, Rat.le_trans bridge high⟩, ⟨Rat.le_trans low bridge, high⟩, bridge⟩

abbrev Word := Nat → Bool
abbrev Law := List (Rat × Word)

def sumOn {A : Type} (f : A → Rat) : List A → Rat
  | [] => 0
  | a :: rest => f a + sumOn f rest

def mass (law : Law) : Rat := sumOn Prod.fst law
def event (law : Law) (f : Word → Bool) : Rat := sumOn (fun w => if f w.2 then w.1 else 0) law
def Valid (law : Law) : Prop := (∀ w ∈ law, 0 ≤ w.1) ∧ mass law = 1

def parity (w : Word) : Nat → Bool
  | 0 => false
  | n + 1 => Bool.xor (parity w n) (w n)

private theorem sum_add {A : Type} (f g : A → Rat) (xs : List A) :
    sumOn (fun a => f a + g a) xs = sumOn f xs + sumOn g xs := by
  induction xs with
  | nil => simp [sumOn, Rat.zero_add]
  | cons a xs ih => simp only [sumOn, ih, Rat.add_assoc, Rat.add_left_comm]

private theorem sum_scale {A : Type} (f : A → Rat) (xs : List A) (k : Rat) :
    sumOn (fun a => k * f a) xs = k * sumOn f xs := by
  induction xs with
  | nil => simp [sumOn, Rat.mul_zero]
  | cons a xs ih => simp only [sumOn, ih, Rat.mul_add]

private theorem sum_congr {A : Type} {f g : A → Rat} {xs : List A}
    (same : ∀ a ∈ xs, f a = g a) : sumOn f xs = sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOn, sumOn, same a List.mem_cons_self, ih (fun b h => same b (List.mem_cons_of_mem a h))]

private theorem sum_append {A : Type} (f : A → Rat) (xs ys : List A) :
    sumOn f (xs ++ ys) = sumOn f xs + sumOn f ys := by
  induction xs with
  | nil => simp [sumOn, Rat.zero_add]
  | cons a xs ih => simp only [List.cons_append, sumOn, ih, Rat.add_assoc]

private theorem sum_two {A B : Type} (xs : List A) (f : B → Rat) (left right : A → B) :
    sumOn f (xs.flatMap fun a => [left a, right a]) =
      sumOn (fun a => f (left a) + f (right a)) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons, sum_append, sumOn, Rat.add_zero, ih]

private theorem sum_mono {A : Type} (f g : A → Rat) (xs : List A)
    (bound : ∀ a ∈ xs, f a ≤ g a) : sumOn f xs ≤ sumOn g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    exact Rat.le_trans (Rat.add_le_add_right.mpr (bound a List.mem_cons_self))
      (Rat.add_le_add_left.mpr (ih (fun b h => bound b (List.mem_cons_of_mem a h))))

private theorem sum_zero {A : Type} (xs : List A) : sumOn (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumOn, ih, Rat.zero_add]

theorem event_unit (law : Law) (valid : Valid law) (f : Word → Bool) :
    Unit (event law f) := by
  constructor
  · rw [← sum_zero law]
    apply sum_mono
    intro a member
    cases h : f a.2
    · simp
    · simpa [h] using valid.1 a member
  · rw [← valid.2]
    apply sum_mono
    intro a member
    cases h : f a.2
    · simpa [h] using valid.1 a member
    · simp

private theorem event_complement (law : Law) (f : Word → Bool) :
    event law f + event law (fun w => !f w) = mass law := by
  rw [event, event, ← sum_add]
  apply sum_congr
  intro a _
  cases f a.2 <;> simp [Rat.zero_add, Rat.add_zero]

private theorem event_exclusive (law : Law) (f g : Word → Bool)
    (exclusive : ∀ w, ¬ (f w = true ∧ g w = true)) :
    event law (fun w => f w || g w) = event law f + event law g := by
  rw [event, event, event, ← sum_add]
  apply sum_congr
  intro a _
  cases h : f a.2 <;> cases h' : g a.2 <;> simp [Rat.zero_add, Rat.add_zero]
  exact (exclusive a.2 ⟨h, h'⟩).elim

private theorem event_congr (law : Law) {f g : Word → Bool} (same : ∀ w, f w = g w) :
    event law f = event law g :=
  sum_congr (fun a _ => by rw [same])

theorem law_pairable (law : Law) (valid : Valid law) (f g : Word → Bool) :
    Pairable (event law f) (event law g) (event law (fun w => Bool.xor (f w) (g w))) := by
  let tt := event law (fun w => f w && g w)
  let tf := event law (fun w => f w && !g w)
  let ft := event law (fun w => !f w && g w)
  let ff := event law (fun w => !f w && !g w)
  have left : event law f = tt + tf := by
    rw [← event_exclusive]
    · apply event_congr; intro w; cases f w <;> cases g w <;> rfl
    · intro w; cases f w <;> cases g w <;> simp
  have right : event law g = tt + ft := by
    rw [← event_exclusive]
    · apply event_congr; intro w; cases f w <;> cases g w <;> rfl
    · intro w; cases f w <;> cases g w <;> simp
  have xored : event law (fun w => Bool.xor (f w) (g w)) = tf + ft := by
    rw [← event_exclusive]
    · apply event_congr; intro w; cases f w <;> cases g w <;> rfl
    · intro w; cases f w <;> cases g w <;> simp
  have other : event law (fun w => !f w) = ft + ff := by
    rw [← event_exclusive]
    · apply event_congr; intro w; cases f w <;> cases g w <;> rfl
    · intro w; cases f w <;> cases g w <;> simp
  have all := event_complement law f
  rw [valid.2, left, other] at all
  have a : 0 ≤ tt := (event_unit law valid _).1
  have b : 0 ≤ tf := (event_unit law valid _).1
  have c : 0 ≤ ft := (event_unit law valid _).1
  have d : 0 ≤ ff := (event_unit law valid _).1
  rw [left, right, xored]
  unfold Pairable
  grind

def row (a : Rat) (x : Bool) : Rat := if x then a else 1 - a

def kernel (a b c : Rat) (x y : Bool) : Rat :=
  if row a x = 0 then (if y then 0 else 1) else cell a b c x y / row a x

private theorem row_sum (a b c : Rat) (x : Bool) :
    cell a b c x false + cell a b c x true = row a x := by
  cases x
  · exact (cell_means a b c).2.1
  · exact (cell_means a b c).1

theorem kernel_replay {a b c : Rat} (table : Pairable a b c) (x : Bool) :
    kernel a b c x false + kernel a b c x true = 1 ∧
      ∀ y, row a x * kernel a b c x y = cell a b c x y := by
  have nonnegative := (cells_nonnegative a b c).mp table x
  have sum := row_sum a b c x
  by_cases zero : row a x = 0
  · have both : cell a b c x false = 0 ∧ cell a b c x true = 0 := by
      have h0 := nonnegative false
      have h1 := nonnegative true
      grind
    refine ⟨by simp [kernel, zero, Rat.add_zero], fun y => ?_⟩
    cases y <;> simp [zero, both.1, both.2, Rat.zero_mul]
  · have rebuild (y) : row a x * kernel a b c x y = cell a b c x y := by
      simp only [kernel, zero, ite_false]
      rw [Rat.mul_comm, Rat.div_mul_cancel zero]
    refine ⟨?_, rebuild⟩
    have total : row a x * (kernel a b c x false + kernel a b c x true) = row a x * 1 := by
      rw [Rat.mul_add, rebuild, rebuild, sum, Rat.mul_one]
    have canceled := congrArg (fun v => v / row a x) total
    rw [Rat.mul_comm (row a x), Rat.mul_div_cancel zero, Rat.mul_comm (row a x),
      Rat.mul_div_cancel zero] at canceled
    exact canceled

private theorem kernel_nonnegative {a b c : Rat} (ua : Unit a) (p : Pairable a b c)
    (x y : Bool) : 0 ≤ kernel a b c x y := by
  by_cases zero : row a x = 0
  · cases y <;> simp [kernel, zero] <;> decide
  · have nonnegative : 0 ≤ row a x := by
      cases x
      · exact (Rat.le_iff_sub_nonneg _ _).mp ua.2
      · exact ua.1
    have positive : 0 < row a x := by grind
    apply Rat.le_of_mul_le_mul_left _ positive
    rw [Rat.mul_zero, (kernel_replay p x).2]
    exact (cells_nonnegative a b c).mp p x y

def write (w : Word) (i : Nat) (y : Bool) : Word :=
  fun j => if j = i then y else w j

def extend (law : Law) (i : Nat) (transition : Bool → Bool → Rat) : Law :=
  law.flatMap fun w =>
    [(w.1 * transition (parity w.2 i) false, write w.2 i false),
     (w.1 * transition (parity w.2 i) true, write w.2 i true)]

private theorem parity_congr (a b : Word) (n : Nat) (same : ∀ i < n, a i = b i) :
    parity a n = parity b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity, parity, ih (fun i hi => same i (by omega)), same n (by omega)]

private theorem parity_write (w : Word) (i : Nat) (y : Bool) :
    parity (write w i y) (i + 1) = Bool.xor (parity w i) y := by
  rw [parity, parity_congr (write w i y) w i (fun j hj => by simp [write, show j ≠ i by omega])]
  simp [write]

private theorem extend_sum (law : Law) (i : Nat) (transition : Bool → Bool → Rat)
    (f : Rat × Word → Rat) :
    sumOn f (extend law i transition) =
      sumOn (fun a => f (a.1 * transition (parity a.2 i) false, write a.2 i false) +
        f (a.1 * transition (parity a.2 i) true, write a.2 i true)) law := by
  exact sum_two law f _ _

private theorem extend_preserves (law : Law) (i : Nat) (t : Bool → Bool → Rat)
    (normalize : ∀ x, t x false + t x true = 1)
    (f : Word → Bool) (independent : ∀ w y, f (write w i y) = f w) :
    event (extend law i t) f = event law f := by
  rw [event, extend_sum, event]
  apply sum_congr
  intro a _
  simp only [independent]
  cases f a.2
  · simp [Rat.zero_add]
  · simp only [ite_true, ← Rat.mul_add, normalize, Rat.mul_one]

private theorem event_true (law : Law) : event law (fun _ => true) = mass law := by
  simp only [event, mass, ite_true]

private theorem extend_valid (law : Law) (i : Nat) (t : Bool → Bool → Rat)
    (valid : Valid law) (normalize : ∀ x, t x false + t x true = 1)
    (nonnegative : ∀ x y, 0 ≤ t x y) : Valid (extend law i t) := by
  constructor
  · intro a member
    obtain ⟨w, hw, chosen⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at chosen
    rcases chosen with rfl | rfl <;> exact Rat.mul_nonneg (valid.1 w hw) (nonnegative _ _)
  · have same := extend_preserves law i t normalize (fun _ => true) (fun _ _ => rfl)
    rw [event_true, event_true] at same
    exact same.trans valid.2

private theorem weighted_selector (law : Law) (f : Word → Bool) (k : Bool → Rat) :
    sumOn (fun a => a.1 * k (f a.2)) law =
      k false * event law (fun w => !f w) + k true * event law f := by
  simp only [event, ← sum_scale, ← sum_add]
  apply sum_congr
  intro a _
  by_cases h : f a.2 = true
  · simp [h, Rat.mul_zero, Rat.zero_add, Rat.mul_comm]
  · have f0 : f a.2 = false := by cases h' : f a.2 <;> simp_all
    simp [f0, Rat.mul_zero, Rat.add_zero, Rat.mul_comm]

private theorem extend_event (law : Law) (i : Nat) (t : Bool → Bool → Rat)
    (f : Word → Bool) (g : Bool → Bool → Bool)
    (view : ∀ w y, f (write w i y) = g (parity w i) y) :
    event (extend law i t) f =
      ((if g false false then t false false else 0) + (if g false true then t false true else 0)) *
        event law (fun w => !parity w i) +
      ((if g true false then t true false else 0) + (if g true true then t true true else 0)) *
        event law (fun w => parity w i) := by
  rw [event, extend_sum]
  let k (x : Bool) := (if g x false then t x false else 0) + (if g x true then t x true else 0)
  rw [← weighted_selector law (fun w => parity w i) k]
  apply sum_congr
  intro a _
  simp only [view, k, Rat.mul_add]
  have distribute (flag : Bool) (v : Rat) :
      (if flag then a.1 * v else 0) = a.1 * (if flag then v else 0) := by
    cases flag <;> simp [Rat.mul_zero]
  rw [distribute, distribute]

def Fits (law : Law) (p : Nat → Rat) (n : Nat) : Prop :=
  ∀ i < n, event law (fun w => w i) = p i

def Feasible (p : Nat → Rat) (n : Nat) (odd : Rat) : Prop :=
  ∃ law, Valid law ∧ Fits law p n ∧ event law (fun w => parity w n) = odd

private theorem expand_law (p : Nat → Rat) (n : Nat) (a c : Rat)
    (prev : Feasible p n a) (paired : Pairable a (p n) c) : Feasible p (n + 1) c := by
  obtain ⟨law, valid, fit, oldOdd⟩ := prev
  let t := kernel a (p n) c
  have complement : event law (fun w => !parity w n) = 1 - a := by
    have same := event_complement law (fun w => parity w n)
    rw [oldOdd, valid.2] at same
    grind
  have normalize (x) : t x false + t x true = 1 := (kernel_replay paired x).1
  have replay (x y) : t x y * row a x = cell a (p n) c x y := by
    rw [Rat.mul_comm]
    exact (kernel_replay paired x).2 y
  have ua := oldOdd ▸ event_unit law valid (fun w => parity w n)
  refine ⟨extend law n t, extend_valid law n t valid normalize (kernel_nonnegative ua paired), ?_, ?_⟩
  · intro i bound
    by_cases last : i = n
    · subst i
      rw [extend_event law n t (fun w => w n) (fun _ y => y) (fun w y => by simp [write])]
      change (0 + t false true) * _ + (0 + t true true) * _ = _
      rw [Rat.zero_add, Rat.zero_add, oldOdd, complement]
      change t false true * row a false + t true true * row a true = p n
      rw [replay, replay]
      exact (cell_means a (p n) c).2.2.1
    · rw [extend_preserves law n t normalize (fun w => w i) (fun w y => by simp [write, last])]
      exact fit i (by omega)
  · rw [extend_event law n t (fun w => parity w (n + 1)) Bool.xor (fun w y => parity_write w n y)]
    change (0 + t false true) * _ + (t true false + 0) * _ = c
    rw [Rat.zero_add, Rat.add_zero, complement, oldOdd]
    change t false true * row a false + t true false * row a true = c
    rw [replay, replay]
    exact (cell_means a (p n) c).2.2.2

theorem feasible_step (p : Nat → Rat) (n : Nat) (c : Rat) :
    Feasible p (n + 1) c ↔ ∃ a, Feasible p n a ∧ Pairable a (p n) c := by
  constructor
  · rintro ⟨law, valid, fits, odd⟩
    let a := event law (fun w => parity w n)
    refine ⟨a, ⟨law, valid, fun i hi => fits i (by omega), rfl⟩, ?_⟩
    have h := law_pairable law valid (fun w => parity w n) (fun w => w n)
    rw [fits n (by omega), show event law (fun w => Bool.xor (parity w n) (w n)) =
        event law (fun w => parity w (n + 1)) from rfl, odd] at h
    exact h
  · rintro ⟨a, prev, pair⟩
    exact expand_law p n a c prev pair

def bounds (p : Nat → Rat) : Nat → Rat × Rat
  | 0 => (0, 0)
  | n + 1 =>
      let (lo, hi) := bounds p n
      (nextLo lo hi (p n), nextHi lo hi (p n))

private theorem bounds_valid (p : Nat → Rat) (n : Nat) (unit : ∀ i < n, Unit (p i)) :
    Unit (bounds p n).1 ∧ Unit (bounds p n).2 ∧ (bounds p n).1 ≤ (bounds p n).2 := by
  induction n with
  | zero =>
    have zeroUnit : Unit 0 := ⟨Rat.le_refl, by decide⟩
    exact ⟨zeroUnit, zeroUnit, Rat.le_refl⟩
  | succ n ih =>
    obtain ⟨hl, hh, ordered⟩ := ih (fun i hi => unit i (by omega))
    exact interval_step_valid hl hh ordered (unit n (by omega))

theorem bounds_exact (p : Nat → Rat) (n : Nat) (unit : ∀ i < n, Unit (p i)) (c : Rat) :
    Feasible p n c ↔ InInterval (bounds p n).1 (bounds p n).2 c := by
  induction n generalizing c with
  | zero =>
    change Feasible p 0 c ↔ InInterval 0 0 c
    constructor
    · rintro ⟨law, _, _, h⟩
      have none : event law (fun w => parity w 0) = 0 := sum_zero _
      rw [← h, none]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    · rintro ⟨lo, hi⟩
      have eq : c = 0 := Rat.le_antisymm hi lo
      subst c
      refine ⟨[(1, fun _ => false)], ⟨?_, ?_⟩, ?_, by decide +kernel⟩
      · intro w member
        obtain rfl := List.mem_singleton.mp member
        change (0 : Rat) ≤ 1
        decide
      · change (1 : Rat) + 0 = 1
        exact Rat.add_zero _
      · intro i hi
        omega
  | succ n ih =>
    have prev := fun i (hi : i < n) => unit i (by omega)
    obtain ⟨hl, hh, ordered⟩ := bounds_valid p n prev
    rw [feasible_step]
    exact (exists_congr fun a => and_congr (ih prev a) Iff.rfl).trans
      (interval_step hl hh ordered (unit n (by omega))).symm

theorem minimum_odd (p : Nat → Rat) (n : Nat) (unit : ∀ i < n, Unit (p i)) :
    Feasible p n (bounds p n).1 ∧ ∀ c, Feasible p n c → (bounds p n).1 ≤ c := by
  obtain ⟨_, _, ordered⟩ := bounds_valid p n unit
  exact ⟨(bounds_exact p n unit _).mpr ⟨Rat.le_refl, ordered⟩,
    fun c feasible => ((bounds_exact p n unit c).mp feasible).1⟩

def edges (n : Nat) (vertex : Word) (i : Nat) : Bool :=
  Bool.xor (vertex i) (vertex (if i + 1 = n then 0 else i + 1))

def vertices (start : Bool) (edge : Word) : Word :=
  fun i => Bool.xor start (parity edge i)

private theorem xor_cancel (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem open_edges (n : Nat) (v : Word) (k : Nat) (within : k < n) :
    parity (edges n v) k = Bool.xor (v 0) (v k) := by
  induction k with
  | zero => cases v 0 <;> rfl
  | succ k ih =>
    rw [parity, ih (by omega)]
    simp only [edges, show k + 1 ≠ n by omega, ite_false, xor_cancel]

theorem vertex_edges_even (n : Nat) (v : Word) : parity (edges n v) n = false := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [parity, open_edges (k + 1) v k (by omega)]
    simp only [edges, ite_true, xor_cancel, Bool.xor_self]

theorem even_edges_realize (n : Nat) (bits : Word) (even : parity bits n = false)
    (start : Bool) (i : Nat) : edges n (vertices start bits) i = bits i := by
  have step (a b c : Bool) : Bool.xor (Bool.xor a b) (Bool.xor a (Bool.xor b c)) = c := by
    cases a <;> cases b <;> cases c <;> rfl
  unfold edges
  split
  · rename_i last
    have closes : Bool.xor (parity bits i) (bits i) = false := by
      change parity bits (i + 1) = false
      rwa [last]
    have same : vertices start bits 0 = vertices start bits (i + 1) := by
      change Bool.xor start false = Bool.xor start (Bool.xor (parity bits i) (bits i))
      rw [closes]
    rw [same]
    exact step start (parity bits i) (bits i)
  · exact step start (parity bits i) (bits i)

def CycleFits (law : Law) (p : Nat → Rat) (n : Nat) : Prop :=
  ∀ i < n, ∀ d first : Bool,
    event law (fun v => (edges n v i == d) && (v i == first)) =
      if d then p i / 2 else (1 - p i) / 2

theorem uniform_row_form (p00 p01 p10 p11 : Rat)
    (leftZero : p00 + p01 = 1 / 2) (rightZero : p00 + p10 = 1 / 2)
    (leftOne : p10 + p11 = 1 / 2) :
    p00 = (1 - (p01 + p10)) / 2 ∧ p11 = (1 - (p01 + p10)) / 2 ∧
      p01 = (p01 + p10) / 2 ∧ p10 = (p01 + p10) / 2 := by
  grind

def push (law : Law) (f : Word → Word) : Law := law.map fun a => (a.1, f a.2)

private theorem push_sum (law : Law) (f : Word → Word) (g : Rat × Word → Rat) :
    sumOn g (push law f) = sumOn (fun a => g (a.1, f a.2)) law := by
  induction law with
  | nil => rfl
  | cons a rest ih =>
    simp only [push, List.map_cons, sumOn]
    exact congrArg (_ + ·) ih

private theorem push_event (law : Law) (f : Word → Word) (g : Word → Bool) :
    event (push law f) g = event law (fun w => g (f w)) :=
  push_sum law f _

private theorem positive_even (law : Law) (n : Nat)
    (nonnegative : ∀ a ∈ law, 0 ≤ a.1) (zero : event law (fun w => parity w n) = 0)
    (a : Rat × Word) (member : a ∈ law) : parity a.2 n = false ∨ a.1 = 0 := by
  have nonneg : ∀ w ∈ law, 0 ≤ (if parity w.2 n then w.1 else 0) := by
    intro w hw
    cases q : parity w.2 n
    · simp
    · simpa [q] using nonnegative w hw
  have term_le {A : Type} (f : A → Rat) (xs : List A) (a : A) (mem : a ∈ xs)
      (nonneg : ∀ b ∈ xs, 0 ≤ f b) : f a ≤ sumOn f xs := by
    induction xs with
    | nil => contradiction
    | cons b bs ih =>
      have tailPos (c) (hc : c ∈ bs) := nonneg c (List.mem_cons_of_mem b hc)
      have totalPos : 0 ≤ sumOn f bs := by
        rw [← sum_zero bs]
        exact sum_mono _ _ _ tailPos
      rw [sumOn]
      rcases List.mem_cons.mp mem with rfl | later
      · have lower : f a + 0 ≤ f a + sumOn f bs := Rat.add_le_add_left.mpr totalPos
        simpa only [Rat.add_zero] using lower
      · have lower : f b + f a ≤ f b + sumOn f bs := Rat.add_le_add_left.mpr (ih later tailPos)
        have head : 0 + f a ≤ f b + f a := Rat.add_le_add_right.mpr (nonneg b List.mem_cons_self)
        simpa only [Rat.zero_add] using Rat.le_trans head lower
  have limit := term_le (fun w => if parity w.2 n then w.1 else 0) law a member nonneg
  change (if parity a.2 n then a.1 else 0) ≤ event law (fun w => parity w n) at limit
  cases h : parity a.2 n
  · exact Or.inl rfl
  · exact Or.inr (Rat.le_antisymm (by simpa [h, zero] using limit) (nonnegative a member))

def balance (law : Law) : Law := law.flatMap fun a =>
  [(a.1 / 2, vertices false a.2), (a.1 / 2, vertices true a.2)]

private theorem balance_valid (law : Law) (valid : Valid law) : Valid (balance law) := by
  constructor
  · intro a member
    obtain ⟨w, present, entries⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at entries
    rcases entries with rfl | rfl <;> exact half_nonnegative (valid.1 w present)
  · have massSame : mass (balance law) = mass law := by
      rw [mass, balance, sum_two, mass]
      apply sum_congr
      intro a _
      change a.1 / 2 + a.1 / 2 = a.1
      grind
    exact massSame.trans valid.2

private theorem balance_row (law : Law) (n i : Nat) (d first : Bool)
    (valid : Valid law) (zero : event law (fun w => parity w n) = 0) :
    event (balance law) (fun v => (edges n v i == d) && (v i == first)) =
      event law (fun w => w i == d) / 2 := by
  rw [event, balance, sum_two]
  have sums :
      sumOn (fun a : Rat × Word =>
        (if (edges n (vertices false a.2) i == d) && (vertices false a.2 i == first) then a.1 / 2 else 0) +
        (if (edges n (vertices true a.2) i == d) && (vertices true a.2 i == first) then a.1 / 2 else 0))
        law = sumOn (fun a : Rat × Word => if a.2 i == d then a.1 / 2 else 0) law := by
    apply sum_congr
    intro a member
    rcases positive_even law n valid.1 zero a member with even | vanishes
    · simp only [even_edges_realize n a.2 even]
      cases ph : parity a.2 i <;> cases a.2 i <;> cases first <;> cases d <;>
        simp [vertices, ph, Rat.zero_add, Rat.add_zero]
    · simp [vanishes, Rat.div_def, Rat.zero_mul, Rat.add_zero]
  rw [sums, event, Rat.div_def, Rat.mul_comm, ← sum_scale]
  apply sum_congr
  intro a _
  by_cases h : (a.2 i == d) = true
  · simp [h, Rat.div_def, Rat.mul_comm]
  · simp [h, Rat.mul_zero]

theorem cycle_edge_equiv (p : Nat → Rat) (n : Nat) :
    (∃ law, Valid law ∧ CycleFits law p n) ↔ Feasible p n 0 := by
  constructor
  · rintro ⟨law, valid, fits⟩
    refine ⟨push law (edges n), ⟨?_, (push_sum law (edges n) Prod.fst).trans valid.2⟩, ?_, ?_⟩
    · intro w present
      obtain ⟨a, member, rfl⟩ := List.mem_map.mp present
      exact valid.1 a member
    · intro i bound
      rw [push_event]
      let f (v : Word) := edges n v i && !v i
      let g (v : Word) := edges n v i && v i
      have split := event_exclusive law f g (fun v => by
        dsimp [f, g]
        cases edges n v i <;> cases v i <;> simp)
      have means : event law f + event law g = p i := by
        have lf : event law f = p i / 2 := (event_congr law (fun v => by
          dsimp [f]; cases edges n v i <;> cases v i <;> rfl)).trans (fits i bound true false)
        have lg : event law g = p i / 2 := (event_congr law (fun v => by
          dsimp [g]; cases edges n v i <;> cases v i <;> rfl)).trans (fits i bound true true)
        rw [lf, lg]
        grind
      rw [← split] at means
      exact (event_congr law (fun v => by dsimp [f, g]; cases edges n v i <;> cases v i <;> rfl)).trans means
    · rw [push_event]
      exact (event_congr law (fun v => vertex_edges_even n v)).trans (sum_zero law)
  · rintro ⟨law, valid, fits, zero⟩
    refine ⟨balance law, balance_valid law valid, ?_⟩
    intro i hi d first
    rw [balance_row law n i d first valid zero]
    cases d
    · have other := event_complement law (fun w => w i)
      rw [fits i hi, valid.2] at other
      have complement : event law (fun w => !w i) = 1 - p i := by grind
      have same : event law (fun w => w i == false) = event law (fun w => !w i) :=
        event_congr law (fun w => by cases w i <;> rfl)
      rw [same, complement]
      rfl
    · have same : event law (fun w => w i == true) = event law (fun w => w i) :=
        event_congr law (fun w => by cases w i <;> rfl)
      rw [same, fits i hi]
      rfl

theorem cycle_feasible_iff (p : Nat → Rat) (n : Nat) (unit : ∀ i < n, Unit (p i)) :
    (∃ law, Valid law ∧ CycleFits law p n) ↔ (bounds p n).1 = 0 := by
  rw [cycle_edge_equiv, bounds_exact p n unit]
  obtain ⟨hl, hh, _⟩ := bounds_valid p n unit
  exact ⟨fun h => Rat.le_antisymm h.1 hl.1, fun eq => ⟨eq ▸ Rat.le_refl, hh.1⟩⟩

#print axioms cells_nonnegative
#print axioms cell_means
#print axioms interval_step
#print axioms interval_step_valid
#print axioms law_pairable
#print axioms kernel_replay
#print axioms feasible_step
#print axioms bounds_exact
#print axioms minimum_odd
#print axioms vertex_edges_even
#print axioms even_edges_realize
#print axioms uniform_row_form
#print axioms cycle_edge_equiv
#print axioms cycle_feasible_iff

def deviation (p : Rat) (bit : Bool) : Rat := if bit then 1 - p else p

def templateCost (p : Nat → Rat) (word : Word) : Nat → Rat
  | 0 => 0
  | n + 1 => templateCost p word n + deviation (p n) (word n)

/-- The empty odd state has a sentinel cost of two. After the first step both
states are reachable and their costs are attained. -/
def templateCosts (p : Nat → Rat) : Nat → Rat × Rat
  | 0 => (0, 2)
  | n + 1 =>
    let (even, odd) := templateCosts p n
    (min (even + p n) (odd + (1 - p n)), min (odd + p n) (even + (1 - p n)))

def costAt (p : Nat → Rat) (n : Nat) (odd : Bool) : Rat :=
  if odd then (templateCosts p n).2 else (templateCosts p n).1

private theorem min_left (a b : Rat) : min a b ≤ a :=
  (le_min.mp (Rat.le_refl (a := min a b))).1

private theorem min_right (a b : Rat) : min a b ≤ b :=
  (le_min.mp (Rat.le_refl (a := min a b))).2

private theorem min_eq_left {a b : Rat} (h : a ≤ b) : min a b = a := by
  simp only [Rat.min_def, h, ite_true]

private theorem min_eq_right {a b : Rat} (h : b ≤ a) : min a b = b :=
  Rat.le_antisymm (min_right _ _) (le_min.mpr ⟨h, Rat.le_refl⟩)

private theorem cost_step (p : Nat → Rat) (n : Nat) (odd : Bool) :
    costAt p (n + 1) odd =
      min (costAt p n odd + p n) (costAt p n (!odd) + (1 - p n)) := by
  cases odd <;> rfl

private theorem cost_first (p : Nat → Rat) (valid : Unit (p 0)) (bit : Bool) :
    costAt p 1 bit = deviation (p 0) bit := by
  obtain ⟨lo, hi⟩ := valid
  cases bit
  · change min (0 + p 0) (2 + (1 - p 0)) = p 0
    rw [min_eq_left (by grind), Rat.zero_add]
  · change min (2 + p 0) (0 + (1 - p 0)) = 1 - p 0
    rw [min_eq_right (by grind), Rat.zero_add]

private theorem cost_congr (p : Nat → Rat) (a b : Word) (n : Nat)
    (agree : ∀ i < n, a i = b i) : templateCost p a n = templateCost p b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [templateCost, templateCost, ih (fun i hi => agree i (by omega)), agree n (by omega)]

private theorem cost_write (p : Nat → Rat) (w : Word) (n : Nat) (bit : Bool) :
    templateCost p (write w n bit) (n + 1) = templateCost p w n + deviation (p n) bit := by
  rw [templateCost, cost_congr p (write w n bit) w n (fun i hi => by
    simp [write, show i ≠ n by omega])]
  simp [write]

theorem nearest_template (p : Nat → Rat) (n : Nat) (nonempty : 0 < n)
    (valid : ∀ i < n, Unit (p i)) (odd : Bool) :
    (∀ w, parity w n = odd → costAt p n odd ≤ templateCost p w n) ∧
    ∃ w, parity w n = odd ∧ templateCost p w n = costAt p n odd := by
  induction n generalizing odd with
  | zero => omega
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      rw [cost_first p (valid 0 (by omega)) odd]
      refine ⟨?_, ⟨fun _ => odd, ?_, ?_⟩⟩
      · intro w h
        have same : w 0 = odd := by simpa [parity] using h
        simp [templateCost, same, Rat.zero_add]
      · cases odd <;> rfl
      · exact Rat.zero_add _
    · have oldValid i (hi : i < n) : Unit (p i) := valid i (by omega)
      obtain ⟨oldSame, wSame, parSame, costSame⟩ := ih (by omega) oldValid odd
      obtain ⟨oldOther, wOther, parOther, costOther⟩ := ih (by omega) oldValid (!odd)
      rw [cost_step]
      have toggle (a b : Bool) : Bool.xor a true = b ↔ a = !b := by
        cases a <;> cases b <;> decide
      constructor
      · intro w result
        cases b : w n with
        | false =>
          have par : parity w n = odd := by simpa [parity, b] using result
          have bound : costAt p n odd + p n ≤ templateCost p w n + p n :=
            Rat.add_le_add_right.mpr (oldSame w par)
          exact Rat.le_trans (min_left _ _) (by simpa [templateCost, deviation, b] using bound)
        | true =>
          have par : parity w n = !odd := (toggle _ _).mp (by simpa only [parity, b] using result)
          have bound : costAt p n (!odd) + (1 - p n) ≤ templateCost p w n + (1 - p n) :=
            Rat.add_le_add_right.mpr (oldOther w par)
          exact Rat.le_trans (min_right _ _) (by simpa [templateCost, deviation, b] using bound)
      · rcases (Rat.le_total : costAt p n odd + p n ≤ costAt p n (!odd) + (1 - p n) ∨
              costAt p n (!odd) + (1 - p n) ≤ costAt p n odd + p n) with h | h
        · refine ⟨write wSame n false, ?_, ?_⟩
          · simp [parity_write, parSame]
          · rw [cost_write, costSame, min_eq_left h]
            rfl
        · refine ⟨write wOther n true, ?_, ?_⟩
          · rw [parity_write, parOther]
            exact (toggle _ _).mpr rfl
          · rw [cost_write, costOther, min_eq_right h]
            rfl

private theorem clipped_step (e o b : Rat) (unit : Unit b) :
    nextLo (max 0 (1 - o)) (min 1 e) b = max 0 (1 - min (o + b) (e + (1 - b))) ∧
    nextHi (max 0 (1 - o)) (min 1 e) b = min 1 (min (e + b) (o + (1 - b))) := by
  obtain ⟨lo, hi⟩ := unit
  have lower (x : Rat) :
      nextLo (max 0 (1 - o)) (min 1 e) b ≤ x ↔
        0 ≤ x ∧ 1 - o - b ≤ x ∧ b - e ≤ x := by
    simp only [nextLo, max_le]
    rw [show max 0 (1-o) - b ≤ x ↔ max 0 (1-o) ≤ x+b by grind, max_le,
      show b-min 1 e ≤ x ↔ b-x ≤ min 1 e by grind, le_min]
    grind
  have lowerTarget (x : Rat) :
      max 0 (1 - min (o + b) (e + (1 - b))) ≤ x ↔
        0 ≤ x ∧ 1 - o - b ≤ x ∧ b - e ≤ x := by
    rw [max_le, show 1 - min (o + b) (e + (1 - b)) ≤ x ↔
      1 - x ≤ min (o + b) (e + (1 - b)) by grind, le_min]
    grind
  have upper (x : Rat) :
      x ≤ nextHi (max 0 (1 - o)) (min 1 e) b ↔
        x ≤ 1 ∧ x ≤ e + b ∧ x ≤ o + (1 - b) := by
    simp only [nextHi, le_min]
    rw [show x ≤ min 1 e + b ↔ x-b ≤ min 1 e by grind, le_min,
      show x ≤ 2-max 0 (1-o)-b ↔ max 0 (1-o) ≤ 2-b-x by grind, max_le]
    grind
  have upperTarget (x : Rat) :
      x ≤ min 1 (min (e + b) (o + (1 - b))) ↔
        x ≤ 1 ∧ x ≤ e + b ∧ x ≤ o + (1 - b) := by
    simp only [le_min]
  exact ⟨Rat.le_antisymm ((lower _).mpr ((lowerTarget _).mp Rat.le_refl))
    ((lowerTarget _).mpr ((lower _).mp Rat.le_refl)),
    Rat.le_antisymm ((upperTarget _).mpr ((upper _).mp Rat.le_refl))
      ((upper _).mpr ((upperTarget _).mp Rat.le_refl))⟩

theorem parity_distance (p : Nat → Rat) (n : Nat) (valid : ∀ i < n, Unit (p i)) :
    (bounds p n).1 = max 0 (1 - costAt p n true) ∧ (bounds p n).2 = min 1 (costAt p n false) := by
  induction n with
  | zero =>
    change (0 : Rat) = max 0 (1-2) ∧ (0 : Rat) = min 1 0
    decide +kernel
  | succ n ih =>
    obtain ⟨lo, hi⟩ := ih (fun i hi => valid i (by omega))
    change nextLo (bounds p n).1 (bounds p n).2 (p n) = _ ∧
      nextHi (bounds p n).1 (bounds p n).2 (p n) = _
    rw [lo, hi, cost_step, cost_step]
    exact clipped_step (costAt p n false) (costAt p n true) (p n) (valid n (by omega))

def total (n : Nat) (f : Nat → Rat) : Rat := sumOn f (List.range n)

private theorem total_succ (n : Nat) (f : Nat → Rat) :
    total (n + 1) f = total n f + f n := by
  rw [total, List.range_succ, sum_append]
  simp [sumOn, total, Rat.add_zero]

private theorem total_at (n j : Nat) (m : Rat) (present : j < n) :
    total n (fun i => if i = j then m else 0) = m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases last : n = j
    · have zero : total n (fun i => if i = j then m else 0) = 0 := calc
        _ = sumOn (fun _ => 0) (List.range n) := sum_congr (fun i hi => by
          have ne : i ≠ j := by have := List.mem_range.mp hi; omega
          simp only [ne, ite_false])
        _ = _ := sum_zero _
      rw [zero]
      simp only [last, ite_true, Rat.zero_add]
    · simp only [last, ite_false, ih (by omega), Rat.add_zero]

private theorem template_total (p : Nat → Rat) (w : Word) (n : Nat) :
    templateCost p w n = total n (fun i => deviation (p i) (w i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [templateCost, total_succ, ih]

private theorem total_difference (n : Nat) (a b : Nat → Rat) :
    total n (fun i => a i - b i) = total n a - total n b := by
  induction n with
  | zero => change (0 : Rat) = 0 - 0; exact (Rat.sub_self : (0 : Rat) - 0 = 0).symm
  | succ n ih => rw [total_succ, total_succ, total_succ, ih]; grind

def targetCell (p : Rat) (d : Bool) : Rat := if d then p / 2 else (1 - p) / 2

def vertexCell (law : Law) (n i : Nat) (d first : Bool) : Rat :=
  event law (fun v => (edges n v i == d) && (v i == first))

def edgeMean (law : Law) (n i : Nat) : Rat := event law (fun v => edges n v i)

private theorem edge_means_feasible (law : Law) (n : Nat) (valid : Valid law) :
    Feasible (edgeMean law n) n 0 := by
  refine ⟨push law (edges n), ⟨?_, (push_sum law (edges n) Prod.fst).trans valid.2⟩, ?_, ?_⟩
  · intro w present
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp present
    exact valid.1 a member
  · intro i _
    exact push_event law (edges n) (fun w => w i)
  · rw [push_event]
    exact (event_congr law (fun w => vertex_edges_even n w)).trans (sum_zero law)

private theorem cell_sums (law : Law) (n i : Nat) (valid : Valid law) :
    vertexCell law n i true false + vertexCell law n i true true = edgeMean law n i ∧
    vertexCell law n i false false + vertexCell law n i false true = 1 - edgeMean law n i := by
  have group (d : Bool) : vertexCell law n i d false + vertexCell law n i d true =
      event law (fun v => edges n v i == d) := by
    unfold vertexCell
    rw [← event_exclusive]
    · apply event_congr
      intro v
      cases d <;> cases edges n v i <;> cases v i <;> rfl
    · intro v
      cases d <;> cases edges n v i <;> cases v i <;> simp
  have same : event law (fun v => edges n v i == true) = edgeMean law n i :=
    event_congr law (fun v => by cases edges n v i <;> rfl)
  have opp : event law (fun v => edges n v i == false) = event law (fun v => !edges n v i) :=
    event_congr law (fun v => by cases edges n v i <;> rfl)
  have all := event_complement law (fun v => edges n v i)
  rw [valid.2] at all
  refine ⟨(group true).trans same, ?_⟩
  rw [group, opp]
  change edgeMean law n i + _ = 1 at all
  grind

def rowL1 (p : Rat) (law : Law) (n i : Nat) : Rat :=
  (vertexCell law n i true false - targetCell p true).abs +
  (vertexCell law n i true true - targetCell p true).abs +
  ((vertexCell law n i false false - targetCell p false).abs +
   (vertexCell law n i false true - targetCell p false).abs)

def pricedCost (n : Nat) (price p : Nat → Rat) (law : Law) : Rat :=
  total n (fun i => price i * rowL1 (p i) law n i)

private theorem le_abs (v : Rat) : v ≤ v.abs := by
  rcases (Rat.le_total : 0 ≤ v ∨ v ≤ 0) with pos | neg
  · rw [Rat.abs_of_nonneg pos]
    exact Rat.le_refl
  · exact Rat.le_trans neg Rat.abs_nonneg

private theorem neg_le_abs (v : Rat) : -v ≤ v.abs := by
  rw [← Rat.abs_neg]
  exact le_abs (-v)

theorem row_template_gap (p : Rat) (law : Law) (n i : Nat) (valid : Valid law) (t : Bool) :
    2 * (deviation (edgeMean law n i) t - deviation p t) ≤ rowL1 p law n i := by
  let a := vertexCell law n i true false - p / 2
  let b := vertexCell law n i true true - p / 2
  let c := vertexCell law n i false false - (1 - p) / 2
  let d := vertexCell law n i false true - (1 - p) / 2
  have sums := cell_sums law n i valid
  have one : a + b = edgeMean law n i - p := by dsimp [a, b]; grind
  have two : c + d = p - edgeMean law n i := by dsimp [c, d]; grind
  change 2 * (deviation (edgeMean law n i) t - deviation p t) ≤ a.abs + b.abs + (c.abs + d.abs)
  cases t
  · have ha := le_abs a
    have hb := le_abs b
    have hc := neg_le_abs c
    have hd := neg_le_abs d
    dsimp [deviation]
    grind
  · have ha := neg_le_abs a
    have hb := neg_le_abs b
    have hc := le_abs c
    have hd := le_abs d
    dsimp [deviation]
    grind

private theorem row_nonnegative (p : Rat) (law : Law) (n i : Nat) : 0 ≤ rowL1 p law n i := by
  unfold rowL1
  exact Rat.add_nonneg (Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg)
    (Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg)

private theorem price_nonnegative (p price : Nat → Rat) (law : Law) (n : Nat)
    (nonnegative : ∀ i < n, 0 ≤ price i) : 0 ≤ pricedCost n price p law := by
  unfold pricedCost total
  rw [← sum_zero (List.range n)]
  exact sum_mono _ _ _ (fun i hi => Rat.mul_nonneg (nonnegative i (List.mem_range.mp hi))
    (row_nonnegative _ _ _ _))

theorem odd_template_bound (p price : Nat → Rat) (n : Nat) (nonempty : 0 < n)
    (law : Law) (valid : Valid law) (w : Word) (odd : parity w n = true)
    (floor : Rat) (floorPos : 0 ≤ floor) (cheapest : ∀ i < n, floor ≤ price i) :
    2 * floor * (1 - templateCost p w n) ≤ pricedCost n price p law := by
  let q := edgeMean law n
  have qUnit i (_ : i < n) : Unit (q i) := event_unit law valid _
  have compatible := (bounds_exact q n qUnit 0).mp (edge_means_feasible law n valid)
  rw [(parity_distance q n qUnit).1] at compatible
  have threshold : 1 ≤ costAt q n true := by
    have bound := (max_le.mp compatible.1).2
    grind
  have bound := Rat.le_trans threshold ((nearest_template q n nonempty qUnit true).1 w odd)
  have edgeWise (i : Nat) (inside : i < n) :
      floor * (2 * (deviation (q i) (w i) - deviation (p i) (w i))) ≤
      price i * rowL1 (p i) law n i :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (row_template_gap (p i) law n i valid (w i)) floorPos)
      (Rat.mul_le_mul_of_nonneg_right (cheapest i inside) (row_nonnegative _ _ _ _))
  have weighted := sum_mono _ _ (List.range n) (fun i hi => edgeWise i (List.mem_range.mp hi))
  rw [sum_scale, sum_scale] at weighted
  have gap : 1 - templateCost p w n ≤ templateCost q w n - templateCost p w n := by
    simp only [Rat.sub_eq_add_neg]
    exact Rat.add_le_add_right.mpr bound
  have scaled := Rat.mul_le_mul_of_nonneg_left gap
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) floorPos)
  rw [template_total q, template_total p, ← total_difference] at scaled
  rw [template_total p]
  calc
    _ ≤ (2 * floor) * total n (fun i => deviation (q i) (w i) - deviation (p i) (w i)) := scaled
    _ = floor * (2 * sumOn (fun i => deviation (q i) (w i) - deviation (p i) (w i)) (List.range n)) := by
      rw [Rat.mul_comm 2 floor, Rat.mul_assoc]
      rfl
    _ ≤ _ := weighted

def flip (w : Word) (j : Nat) : Word := write w j (!w j)

private theorem flip_parity (w : Word) (n j : Nat) (inside : j < n) :
    parity (flip w j) n = !parity w n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [parity, parity]
    by_cases same : j = n
    · subst j
      rw [parity_congr (flip w n) w n (fun i hi => by simp [flip, write, show i ≠ n by omega])]
      simp only [flip, write, ite_true]
      cases parity w n <;> cases w n <;> rfl
    · rw [ih (by omega)]
      simp only [flip, write, Ne.symm same, ite_false]
      cases parity w n <;> cases w n <;> rfl

private theorem map_sum {A B : Type} (xs : List A) (f : A → B) (g : B → Rat) :
    sumOn g (xs.map f) = sumOn (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, sumOn, ih]

private theorem one_flip_law (w : Word) (n : Nat) (odd : parity w n = true)
    (weight : Nat → Rat) (positive : ∀ j < n, 0 ≤ weight j) (unit : total n weight = 1) :
    Feasible (fun i => deviation (weight i) (w i)) n 0 := by
  let rows := (List.range n).map fun j => (weight j, flip w j)
  have norm : Valid rows := by
    refine ⟨?_, ?_⟩
    · intro a member
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
      exact positive j (List.mem_range.mp hj)
    · dsimp only [mass, rows]
      rw [map_sum]
      exact unit
  have lossAt (i : Nat) (inside : i < n) : event rows (fun v => v i != w i) = weight i := by
    simp only [event, rows, map_sum]
    calc
      _ = total n (fun j => if j = i then weight i else 0) := by
        apply sum_congr
        intro j _
        by_cases same : j = i
        · subst j
          cases h : w i <;> simp [flip, write, h]
        · cases h : w i <;> simp [flip, write, same, Ne.symm same, h]
      _ = _ := total_at n i _ inside
  refine ⟨rows, norm, ?_, ?_⟩
  · intro i inside
    cases h : w i with
    | false =>
      have same : event rows (fun v => v i) = event rows (fun v => v i != w i) :=
        event_congr rows (fun v => by rw [h]; cases v i <;> rfl)
      simpa only [deviation, h, ite_false, Bool.false_eq_true] using same.trans (lossAt i inside)
    | true =>
      have same : event rows (fun v => !v i) = event rows (fun v => v i != w i) :=
        event_congr rows (fun v => by rw [h]; cases v i <;> rfl)
      have both := event_complement rows (fun v => v i)
      rw [same, lossAt i inside, norm.2] at both
      simp only [deviation, h, ite_true]
      grind
  · simp only [rows, event, map_sum]
    calc
      _ = sumOn (fun _ => 0) (List.range n) := by
        apply sum_congr
        intro j inside
        rw [flip_parity w n j (List.mem_range.mp inside), odd]
        rfl
      _ = _ := sum_zero _

def shifted (p : Nat → Rat) (w : Word) (j : Nat) (gap : Rat) (i : Nat) : Rat :=
  deviation (deviation (p i) (w i) + if i = j then gap else 0) (w i)

theorem shift_extends (p : Nat → Rat) (w : Word) (n j : Nat) (inside : j < n)
    (odd : parity w n = true) (unit : ∀ i < n, Unit (p i)) (enough : templateCost p w n ≤ 1) :
    ∃ law, Valid law ∧ CycleFits law (shifted p w j (1 - templateCost p w n)) n := by
  let gap := 1 - templateCost p w n
  let weights := fun i => deviation (p i) (w i) + if i = j then gap else 0
  have positive (i : Nat) (h : i < n) : 0 ≤ weights i := by
    have dev : 0 ≤ deviation (p i) (w i) := by
      cases w i
      · exact (unit i h).1
      · exact (Rat.le_iff_sub_nonneg _ _).mp (unit i h).2
    apply Rat.add_nonneg dev
    split
    · exact (Rat.le_iff_sub_nonneg _ _).mp enough
    · exact Rat.le_refl
  have m : total n weights = 1 := by
    have bump := total_at n j gap inside
    unfold total weights at *
    rw [sum_add, bump]
    change total n (fun i => deviation (p i) (w i)) + gap = 1
    rw [← template_total p w n]
    dsimp [gap]
    grind
  exact (cycle_edge_equiv _ _).mpr (one_flip_law w n odd weights positive m)

theorem symmetric_row_l1 (law : Law) (p : Rat) (q : Nat → Rat) (n i : Nat)
    (fit : CycleFits law q n) (inside : i < n) :
    rowL1 p law n i = 2 * (q i - p).abs := by
  have cell_eq (d first) : vertexCell law n i d first = targetCell (q i) d :=
    fit i inside d first
  simp only [rowL1, cell_eq, targetCell, ite_true, Bool.false_eq_true, ite_false]
  let delta := q i - p
  have a : q i / 2 - p / 2 = delta / 2 := by dsimp [delta]; grind
  have b : (1 - q i) / 2 - (1 - p) / 2 = -(delta / 2) := by dsimp [delta]; grind
  rw [a, b, Rat.abs_neg]
  rcases (Rat.le_total : 0 ≤ delta ∨ delta ≤ 0) with positive | negative
  · rw [Rat.abs_of_nonneg positive, Rat.abs_of_nonneg (half_nonnegative positive)]
    grind
  · have half : delta / 2 ≤ 0 := by grind
    rw [Rat.abs_of_nonpos negative, Rat.abs_of_nonpos half]
    grind

private theorem shifted_row (p : Nat → Rat) (w : Word) (j i : Nat) (gap : Rat)
    (positive : 0 ≤ gap) : (shifted p w j gap i - p i).abs = if i = j then gap else 0 := by
  unfold shifted
  by_cases same : i = j
  · subst i
    simp only [↓reduceIte]
    have up : p j + gap - p j = gap := by grind
    have down : 1 - (1 - p j + gap) - p j = -gap := by grind
    cases w j
    · change (p j + gap - p j).abs = gap
      rw [up, Rat.abs_of_nonneg positive]
    · change (1 - (1 - p j + gap) - p j).abs = gap
      rw [down, Rat.abs_neg, Rat.abs_of_nonneg positive]
  · simp only [same, ite_false, Rat.add_zero]
    have back : 1 - (1 - p i) = p i := by grind
    cases w i
    · change (p i - p i).abs = 0
      rw [Rat.sub_self, Rat.abs_zero]
    · change (1 - (1 - p i) - p i).abs = 0
      rw [back, Rat.sub_self, Rat.abs_zero]

theorem exact_priced_repair (p price : Nat → Rat) (n j : Nat) (inside : j < n)
    (unit : ∀ i < n, Unit (p i)) (pricePos : 0 ≤ price j)
    (cheapest : ∀ i < n, price j ≤ price i) :
    (∀ law, Valid law → 2 * price j * (bounds p n).1 ≤ pricedCost n price p law) ∧
    ∃ law, Valid law ∧ pricedCost n price p law = 2 * price j * (bounds p n).1 := by
  have anyPrice (i : Nat) (hi : i < n) : 0 ≤ price i := Rat.le_trans pricePos (cheapest i hi)
  by_cases zero : (bounds p n).1 = 0
  · rw [zero, Rat.mul_zero]
    refine ⟨fun law _ => price_nonnegative p price law n anyPrice, ?_⟩
    obtain ⟨law, valid, fit⟩ := (cycle_feasible_iff p n unit).mpr zero
    refine ⟨law, valid, ?_⟩
    unfold pricedCost total
    calc
      _ = sumOn (fun _ => 0) (List.range n) := sum_congr fun i hi => by
        rw [symmetric_row_l1 law (p i) p n i fit (List.mem_range.mp hi), Rat.sub_self,
          Rat.abs_zero, Rat.mul_zero, Rat.mul_zero]
      _ = _ := sum_zero _
  · obtain ⟨_, w, odd, minimum⟩ := nearest_template p n (by omega) unit true
    have gapEq : (bounds p n).1 = 1 - templateCost p w n := by
      rw [(parity_distance p n unit).1, ← minimum, Rat.max_def] at zero ⊢
      by_cases nonnegative : 0 ≤ 1 - templateCost p w n
      · simp only [nonnegative, ite_true]
      · simp [nonnegative] at zero
    have gapPos : 0 ≤ 1 - templateCost p w n := by
      rw [← gapEq]
      exact (bounds_valid p n unit).1.1
    constructor
    · intro law valid
      rw [gapEq]
      exact odd_template_bound p price n (by omega) law valid w odd _ pricePos cheapest
    let gap := 1 - templateCost p w n
    let q := shifted p w j gap
    obtain ⟨law, valid, fit⟩ := shift_extends p w n j inside odd unit
      ((Rat.le_iff_sub_nonneg _ _).mpr gapPos)
    refine ⟨law, valid, ?_⟩
    rw [gapEq]
    have paid (i : Nat) (hi : i < n) :
        price i * rowL1 (p i) law n i = if i = j then 2 * price j * gap else 0 := by
      rw [symmetric_row_l1 law (p i) q n i fit hi]
      change price i * (2 * (shifted p w j gap i - p i).abs) = _
      rw [shifted_row p w j i gap gapPos]
      by_cases equal : i = j
      · subst i
        simp only [ite_true]
        rw [← Rat.mul_assoc, Rat.mul_comm (price j) 2]
      · simp [equal, Rat.mul_zero]
    calc
      _ = total n (fun i => if i = j then 2 * price j * gap else 0) :=
        sum_congr fun i hi => paid i (List.mem_range.mp hi)
      _ = _ := total_at n j _ inside

#print axioms nearest_template
#print axioms parity_distance
#print axioms row_template_gap
#print axioms odd_template_bound
#print axioms shift_extends
#print axioms symmetric_row_l1
#print axioms exact_priced_repair

abbrev CycleTable := Nat → Bool → Bool → Rat

def ValidRows (n : Nat) (r : CycleTable) : Prop :=
  (∀ i < n, ∀ d first, 0 ≤ r i d first) ∧
  ∀ i < n, r i false false + r i false true + (r i true false + r i true true) = 1

def UniformSingletons (n : Nat) (r : CycleTable) : Prop :=
  ∀ i < n, ∀ bit : Bool,
    r i false bit + r i true bit = 1 / 2 ∧
    r i false bit + r i true (!bit) = 1 / 2

def LocalSplit (p : Nat → Rat) (n : Nat) (weight : Rat) : Prop :=
  Unit weight ∧ ∃ law r, Valid law ∧ ValidRows n r ∧
    ∀ i < n, ∀ d first, targetCell (p i) d =
      weight * vertexCell law n i d first + (1 - weight) * r i d first

def SymmetricSplit (p : Nat → Rat) (n : Nat) (weight : Rat) : Prop :=
  Unit weight ∧ ∃ (law : Law) (residual : Nat → Rat), Valid law ∧ (∀ i < n, Unit (residual i)) ∧
    ∀ i < n, ∀ d first, targetCell (p i) d =
      weight * vertexCell law n i d first + (1 - weight) * targetCell (residual i) d

theorem symmetric_residual (r : Nat → Rat) (n : Nat) (unit : ∀ i < n, Unit (r i)) :
    ValidRows n (fun i d _ => targetCell (r i) d) ∧
    UniformSingletons n (fun i d _ => targetCell (r i) d) := by
  constructor
  · constructor
    · intro i hi d _
      cases d
      · exact half_nonnegative ((Rat.le_iff_sub_nonneg _ _).mp (unit i hi).2)
      · exact half_nonnegative (unit i hi).1
    · intro i _
      dsimp [targetCell]
      grind
  · intro i _ _
    dsimp [targetCell]
    grind

theorem symmetric_is_split (p : Nat → Rat) (n : Nat) (weight : Rat)
    (split : SymmetricSplit p n weight) : LocalSplit p n weight := by
  obtain ⟨unit, law, residual, valid, rUnit, cells⟩ := split
  exact ⟨unit, law, fun i d _ => targetCell (residual i) d, valid,
    (symmetric_residual residual n rUnit).1, cells⟩

private theorem paired_mixture_bound {t a b r s w : Rat}
    (first : t / 2 = w * a + (1 - w) * r)
    (second : t / 2 = w * b + (1 - w) * s)
    (positive : 0 ≤ (1 - w) * (r + s)) : w * (a + b) ≤ t := by
  have same : t = w * (a + b) + (1 - w) * (r + s) := by
    calc
      _ = t / 2 + t / 2 := by grind
      _ = (w * a + (1 - w) * r) + (w * b + (1 - w) * s) :=
        (congrArg (· + t / 2) first).trans (congrArg ((w * a + (1 - w) * r) + ·) second)
      _ = _ := by simp only [Rat.mul_add, Rat.add_assoc, Rat.add_left_comm]
  rw [same]
  simpa only [Rat.add_zero] using (Rat.add_le_add_left.mpr positive :
    w * (a + b) + 0 ≤ w * (a + b) + (1 - w) * (r + s))

theorem template_limits_local (p : Nat → Rat) (n : Nat) (nonempty : 0 < n)
    (w : Word) (odd : parity w n = true) (weight : Rat) (split : LocalSplit p n weight) :
    weight ≤ templateCost p w n := by
  obtain ⟨unit, law, residual, valid, rValid, rows⟩ := split
  let q := edgeMean law n
  have qUnit i (_ : i < n) : Unit (q i) := event_unit law valid _
  have compatible := (bounds_exact q n qUnit 0).mp (edge_means_feasible law n valid)
  rw [(parity_distance q n qUnit).1] at compatible
  have threshold : 1 ≤ costAt q n true := by
    have bound := (max_le.mp compatible.1).2
    grind
  have bound := Rat.le_trans threshold ((nearest_template q n nonempty qUnit true).1 w odd)
  have remainder := (Rat.le_iff_sub_nonneg _ _).mp unit.2
  have perEdge (i : Nat) (hi : i < n) :
      weight * deviation (q i) (w i) ≤ deviation (p i) (w i) := by
    have sums := cell_sums law n i valid
    change vertexCell law n i true false + vertexCell law n i true true = q i ∧
      vertexCell law n i false false + vertexCell law n i false true = 1 - q i at sums
    cases b : w i with
    | false =>
      have a := rows i hi true false
      have b' := rows i hi true true
      have pos := Rat.mul_nonneg remainder (Rat.add_nonneg (rValid.1 i hi true false)
        (rValid.1 i hi true true))
      change weight * q i ≤ p i
      rw [← sums.1]
      exact paired_mixture_bound a b' pos
    | true =>
      have a := rows i hi false false
      have b' := rows i hi false true
      have pos := Rat.mul_nonneg remainder (Rat.add_nonneg (rValid.1 i hi false false)
        (rValid.1 i hi false true))
      change weight * (1 - q i) ≤ 1 - p i
      rw [← sums.2]
      exact paired_mixture_bound a b' pos
  have all := sum_mono _ _ (List.range n) (fun i hi => perEdge i (List.mem_range.mp hi))
  rw [sum_scale] at all
  have marginals : weight * templateCost q w n ≤ templateCost p w n := by
    rw [template_total q, template_total p]
    exact all
  have scaled := Rat.mul_le_mul_of_nonneg_left bound unit.1
  rw [Rat.mul_one] at scaled
  exact Rat.le_trans scaled marginals

def idealProfile (w : Word) (i : Nat) : Rat := if w i then 1 else 0

private theorem ideal_unit (w : Word) (i : Nat) : Unit (idealProfile w i) := by
  unfold idealProfile Unit
  cases w i <;> decide

private theorem deviation_nonnegative (p : Rat) (t : Bool) (unit : Unit p) :
    0 ≤ deviation p t := by
  cases t
  · exact unit.1
  · exact (Rat.le_iff_sub_nonneg _ _).mp unit.2

private theorem template_cost_nonnegative (p : Nat → Rat) (w : Word) (n : Nat)
    (unit : ∀ i < n, Unit (p i)) : 0 ≤ templateCost p w n := by
  rw [template_total, total, ← sum_zero (List.range n)]
  exact sum_mono _ _ _ (fun i hi => deviation_nonnegative _ _ (unit i (List.mem_range.mp hi)))

private theorem template_term (p : Nat → Rat) (w : Word) (n i : Nat) (inside : i < n)
    (unit : ∀ j < n, Unit (p j)) : deviation (p i) (w i) ≤ templateCost p w n := by
  rw [template_total, ← total_at n i (deviation (p i) (w i)) inside]
  apply sum_mono
  intro j mem
  by_cases same : j = i
  · subst j
    simp
  · simp only [same, ite_false]
    exact deviation_nonnegative _ _ (unit j (List.mem_range.mp mem))

private theorem blend_cells (weight p localP r : Rat)
    (profile : p = weight * localP + (1 - weight) * r) (d : Bool) :
    targetCell p d = weight * targetCell localP d + (1 - weight) * targetCell r d := by
  cases d <;> dsimp [targetCell] <;> grind

theorem odd_template_split (p : Nat → Rat) (n : Nat) (nonempty : 0 < n)
    (unit : ∀ i < n, Unit (p i)) (w : Word) (odd : parity w n = true)
    (budget : templateCost p w n ≤ 1) : SymmetricSplit p n (templateCost p w n) := by
  let weight := templateCost p w n
  have nonnegative : 0 ≤ weight := template_cost_nonnegative p w n unit
  have unitMass : Unit weight := ⟨nonnegative, budget⟩
  let perEdge := fun i => deviation (p i) (w i)
  let r := fun i => if weight = 0 then (if i = 0 then 1 else 0) else perEdge i / weight
  have rNonnegative (i : Nat) (hi : i < n) : 0 ≤ r i := by
    by_cases zero : weight = 0
    · simp only [r, zero, ite_true]
      split <;> decide
    · have positive : 0 < weight := by grind
      apply Rat.le_of_mul_le_mul_right _ positive
      simp only [r, zero, ite_false, Rat.zero_mul, Rat.div_mul_cancel zero]
      exact deviation_nonnegative _ _ (unit i hi)
  have massEq : total n r = 1 := by
    by_cases zero : weight = 0
    · simpa only [r, zero, ite_true] using total_at n 0 1 nonempty
    · simp only [r, zero, ite_false, Rat.div_def, total]
      rw [show (fun i => perEdge i * weight⁻¹) =
          (fun i => weight⁻¹ * perEdge i) by funext i; rw [Rat.mul_comm],
        sum_scale]
      change weight⁻¹ * total n perEdge = 1
      rw [← template_total p w n]
      change weight⁻¹ * weight = 1
      rw [Rat.mul_comm, Rat.mul_inv_cancel _ zero]
  have recovered (i : Nat) (hi : i < n) : weight * r i = perEdge i := by
    by_cases zero : weight = 0
    · have le := template_term p w n i hi unit
      have pos := deviation_nonnegative (p i) (w i) (unit i hi)
      change perEdge i ≤ weight at le
      rw [zero] at le
      rw [zero, Rat.zero_mul, Rat.le_antisymm le pos]
    · simp only [r, zero, ite_false]
      rw [Rat.mul_comm, Rat.div_mul_cancel zero]
  let localProfile := fun i => deviation (r i) (w i)
  obtain ⟨law, valid, fit⟩ := (cycle_edge_equiv localProfile n).mpr
    (one_flip_law w n odd r rNonnegative massEq)
  refine ⟨unitMass, law, idealProfile w, valid, fun i _ => ideal_unit w i, ?_⟩
  intro i hi d first
  have profile : p i = weight * localProfile i + (1 - weight) * idealProfile w i := by
    have formula := recovered i hi
    cases b : w i <;> simp [localProfile, deviation, idealProfile, perEdge, b] at formula ⊢ <;> grind
  rw [show vertexCell law n i d first = targetCell (localProfile i) d from fit i hi d first]
  exact blend_cells weight (p i) (localProfile i) (idealProfile w i) profile d

theorem exact_cycle_local_mass (p : Nat → Rat) (n : Nat) (nonempty : 0 < n)
    (unit : ∀ i < n, Unit (p i)) :
    (∀ weight, LocalSplit p n weight → weight ≤ 1 - (bounds p n).1) ∧
      SymmetricSplit p n (1 - (bounds p n).1) := by
  by_cases zero : (bounds p n).1 = 0
  · simp only [zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    refine ⟨fun _ split => split.1.2, ?_⟩
    obtain ⟨law, valid, fit⟩ := (cycle_feasible_iff p n unit).mpr zero
    refine ⟨⟨by decide, Rat.le_refl⟩, law, p, valid, unit, ?_⟩
    intro i hi d first
    rw [show vertexCell law n i d first = targetCell (p i) d from fit i hi d first]
    simp only [Rat.one_mul, Rat.sub_self, Rat.zero_mul, Rat.add_zero]
  · obtain ⟨_, w, odd, minimum⟩ := nearest_template p n nonempty unit true
    have gapEq : (bounds p n).1 = 1 - templateCost p w n := by
      rw [(parity_distance p n unit).1, ← minimum, Rat.max_def] at zero ⊢
      by_cases nonnegative : 0 ≤ 1 - templateCost p w n
      · simp only [nonnegative, ite_true]
      · simp [nonnegative] at zero
    have budget : templateCost p w n ≤ 1 := by
      have pos := (bounds_valid p n unit).1.1
      rw [gapEq] at pos
      exact (Rat.le_iff_sub_nonneg _ _).mpr pos
    have localEq : 1 - (bounds p n).1 = templateCost p w n := by rw [gapEq]; grind
    rw [localEq]
    exact ⟨fun wMass split => template_limits_local p n nonempty w odd wMass split,
      odd_template_split p n nonempty unit w odd budget⟩

#print axioms symmetric_residual
#print axioms symmetric_is_split
#print axioms template_limits_local
#print axioms odd_template_split
#print axioms exact_cycle_local_mass

end BinaryCycleFeasibility
