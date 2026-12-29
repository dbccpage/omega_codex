import Aleph.«0.1.3.2.1.PricedObservation»
import WitnessedDifference.HiddenChordSquare

/-!
# Priced observation for hidden-chord repair

Fix a visible record and mask with both completions feasible. The three
instruments read the chord or one of the two full face parities. The reads
leave the assignment unchanged. Each path pays the sum of its read prices,
and a reached leaf must allow one minimum edit for all its remaining states.
-/

namespace WitnessedDifference.PricedHiddenChordSquare

open EditableChordSquare HiddenChordSquare OmegaCodex.PricedObservation

private def hiddenBit (x : Fin 2) : Bool := x.val == 1

def read (outer : OuterBits) (i : Fin 3) (x : Fin 2) : Bool :=
  if i = 0 then hiddenBit x
  else if i = 1 then (faceDefect (complete outer (hiddenBit x))).1
  else (faceDefect (complete outer (hiddenBit x))).2

def instanceFor (outer : OuterBits) (price : Fin 3 → Nat) : Instance 2 3 Unit (Fin 2) Bool where
  report := fun _ => ()
  question := id
  meas := read outer
  price := price
  den := 1

def cheapest (price : Fin 3 → Nat) : Nat := min (price 0) (min (price 1) (price 2))

def Policy := Tree 3 Bool

def bothStates : List (Fin 2) := [0, 1]

def RepairCorrect (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat) :
    Policy → List (Fin 2) → Prop
  | .leaf, C => ∃ edit, ∀ x ∈ C, MinimumEdit mask (complete outer (hiddenBit x)) edit
  | .ask i next, C => ∀ x ∈ C, RepairCorrect mask outer price (next (read outer i x))
      (branch (instanceFor outer price) i C (read outer i x))

private theorem state_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx := x.isLt
  have h : x.val = 0 ∨ x.val = 1 := by omega
  exact h.imp (fun h => Fin.ext h) (fun h => Fin.ext h)

private theorem instrument_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem read_separates (outer : OuterBits) (i : Fin 3) : read outer i 0 ≠ read outer i 1 := by
  obtain ⟨hc, h₁, h₂⟩ := one_bit_observations outer
  rcases instrument_cases i with rfl | rfl | rfl
  · exact hc
  · exact h₁
  · exact h₂

private theorem read_injective (outer : OuterBits) (i : Fin 3) {x y : Fin 2}
    (h : read outer i x = read outer i y) : x = y := by
  rcases state_cases x with rfl | rfl <;> rcases state_cases y with rfl | rfl
  · rfl
  · exact (read_separates outer i h).elim
  · exact (read_separates outer i h.symm).elim
  · rfl

private theorem both_mem (x : Fin 2) : x ∈ bothStates := by
  rcases state_cases x with rfl | rfl <;> decide

private theorem common_edit_forces_equal (mask : EdgeBits) (outer : OuterBits)
    {edit : EdgeBits} {x y : Fin 2} (hx : MinimumEdit mask (complete outer (hiddenBit x)) edit)
    (hy : MinimumEdit mask (complete outer (hiddenBit y)) edit) : x = y := by
  rcases state_cases x with rfl | rfl <;> rcases state_cases y with rfl | rfl
  · rfl
  · exact (no_common_edit mask outer ⟨edit, hx.1, hy.1⟩).elim
  · exact (no_common_edit mask outer ⟨edit, hy.1, hx.1⟩).elim
  · rfl

private theorem minimum_choices (mask : EdgeBits) (outer : OuterBits) {n₀ n₁ : Nat}
    (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) :
    ∃ choose : Bool → EdgeBits, ∀ b, MinimumEdit mask (complete outer b) (choose b) :=
  (observation_resolves_iff mask outer id h₀ h₁).mpr (by decide)

/-- The generic question may be the hidden state itself: a common minimum edit
exists at a leaf exactly when the hidden state is constant there. -/
theorem repairCorrect_iff_correct (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat)
    {n₀ n₁ : Nat} (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) (t : Policy) (C : List (Fin 2)) :
    RepairCorrect mask outer price t C ↔ Correct (instanceFor outer price) t C := by
  obtain ⟨choose, hchoose⟩ := minimum_choices mask outer h₀ h₁
  induction t generalizing C with
  | leaf =>
    change (∃ edit, ∀ x ∈ C, MinimumEdit mask (complete outer (hiddenBit x)) edit) ↔
      ∀ x ∈ C, ∀ y ∈ C, x = y
    constructor
    · rintro ⟨edit, he⟩ x hx y hy
      exact common_edit_forces_equal mask outer (he x hx) (he y hy)
    · intro he
      cases C with
      | nil => exact ⟨choose false, by simp⟩
      | cons x xs =>
        refine ⟨choose (hiddenBit x), fun y hy => ?_⟩
        rw [he y hy x (by simp)]
        exact hchoose (hiddenBit x)
  | ask i next ih =>
    constructor
    · intro h x hx
      exact (ih _ _).mp (h x hx)
    · intro h x hx
      exact (ih _ _).mpr (h x hx)

def readOnce (i : Fin 3) : Policy := .ask i fun _ => .leaf

/-- An explicit decoder for the two leaves of a one-read policy. -/
theorem readOnce_has_decoder (mask : EdgeBits) (outer : OuterBits) (i : Fin 3) {n₀ n₁ : Nat}
    (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) :
    ∃ decode : Bool → EdgeBits, ∀ x,
      MinimumEdit mask (complete outer (hiddenBit x)) (decode (read outer i x)) := by
  let report (b : Bool) := read outer i (if b then 1 else 0)
  have hs : report false ≠ report true := read_separates outer i
  obtain ⟨decode, hd⟩ := (observation_resolves_iff mask outer report h₀ h₁).mpr hs
  refine ⟨decode, fun x => ?_⟩
  rcases state_cases x with rfl | rfl
  · exact hd false
  · exact hd true

theorem readOnce_correct (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat)
    (i : Fin 3) {n₀ n₁ : Nat} (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) :
    RepairCorrect mask outer price (readOnce i) bothStates := by
  obtain ⟨decode, hd⟩ := readOnce_has_decoder mask outer i h₀ h₁
  intro x _
  refine ⟨decode (read outer i x), fun y hy => ?_⟩
  rw [read_injective outer i ((mem_branch (instanceFor outer price)).mp hy).2]
  exact hd x

private theorem cheapest_le (price : Fin 3 → Nat) (i : Fin 3) : cheapest price ≤ price i := by
  rcases instrument_cases i with rfl | rfl | rfl
  · exact Nat.min_le_left _ _
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

private theorem cheapest_attained (price : Fin 3 → Nat) : ∃ i, price i = cheapest price := by
  by_cases h₀ : price 0 ≤ min (price 1) (price 2)
  · exact ⟨0, (Nat.min_eq_left h₀).symm⟩
  · have hp := Nat.le_of_lt (Nat.lt_of_not_ge h₀)
    by_cases h₁ : price 1 ≤ price 2
    · exact ⟨1, by rw [cheapest, Nat.min_eq_right hp, Nat.min_eq_left h₁]⟩
    · exact ⟨2, by rw [cheapest, Nat.min_eq_right hp,
        Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h₁))]⟩

theorem readOnce_cost (outer : OuterBits) (price : Fin 3 → Nat) (i : Fin 3) :
    wc (instanceFor outer price) (readOnce i) bothStates = price i := by
  simp [wc, bothStates, natMax, pathCost, readOnce, instanceFor]

private theorem price_le_path (outer : OuterBits) (price : Fin 3 → Nat) (i : Fin 3)
    (next : Bool → Policy) (x : Fin 2) :
    price i ≤ pathCost (instanceFor outer price) (.ask i next) x := by
  change price i ≤ price i + _
  omega

theorem every_repair_policy_pays (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat)
    (t : Policy) (h : RepairCorrect mask outer price t bothStates) (x : Fin 2) :
    cheapest price ≤ pathCost (instanceFor outer price) t x := by
  cases t with
  | leaf =>
    obtain ⟨edit, he⟩ := h
    exact (no_common_edit mask outer ⟨edit, (he 0 (both_mem 0)).1, (he 1 (both_mem 1)).1⟩).elim
  | ask i next => exact Nat.le_trans (cheapest_le price i) (price_le_path outer price i next x)

/-- A correct tree attains the least worst-case observation price, and the
lower bound applies to every adaptive tree, including trees with repeat reads. -/
theorem cheapest_adaptive_policy (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat)
    {n₀ n₁ : Nat} (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) :
    (∃ i, price i = cheapest price ∧ RepairCorrect mask outer price (readOnce i) bothStates ∧
      wc (instanceFor outer price) (readOnce i) bothStates = cheapest price) ∧
    ∀ t, RepairCorrect mask outer price t bothStates →
      cheapest price ≤ wc (instanceFor outer price) t bothStates := by
  obtain ⟨i, hi⟩ := cheapest_attained price
  refine ⟨⟨i, hi, readOnce_correct mask outer price i h₀ h₁, (readOnce_cost outer price i).trans hi⟩, ?_⟩
  intro t ht
  exact Nat.le_trans (every_repair_policy_pays mask outer price t ht 0)
    (le_natMax (List.mem_map.mpr ⟨0, both_mem 0, rfl⟩))

private theorem states_eq_both : states 2 = bothStates := by decide

private theorem fiber_eq_both (outer : OuterBits) (price : Fin 3 → Nat) (x : Fin 2) :
    fiber (instanceFor outer price) x = bothStates := by
  unfold fiber
  rw [states_eq_both]
  rfl

private theorem strategy_cost_eq_wc (outer : OuterBits) (price : Fin 3 → Nat)
    (σ : Unit → Policy) : strategyCost (instanceFor outer price) σ =
      wc (instanceFor outer price) (σ ()) bothStates := by
  unfold strategyCost wc
  rw [states_eq_both]

/-- The reusable priced-observation model computes this same minimum. -/
theorem adaptiveOpt_eq_cheapest (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat)
    {n₀ n₁ : Nat} (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) :
    adaptiveOpt (instanceFor outer price) = .fin (cheapest price) := by
  obtain ⟨⟨i, _, hc, hw⟩, hmin⟩ := cheapest_adaptive_policy mask outer price h₀ h₁
  apply (adaptiveOpt_spec (instanceFor outer price) _).mpr
  refine ⟨⟨fun _ => readOnce i, ?_, (strategy_cost_eq_wc outer price _).trans hw⟩, ?_⟩
  · intro x
    rw [fiber_eq_both]
    exact (repairCorrect_iff_correct mask outer price h₀ h₁ _ _).mp hc
  · intro σ hσ
    have hr : RepairCorrect mask outer price (σ ()) bothStates := by
      apply (repairCorrect_iff_correct mask outer price h₀ h₁ _ _).mpr
      have h := hσ 0
      rw [fiber_eq_both] at h
      exact h
    exact (strategy_cost_eq_wc outer price σ).symm ▸ hmin _ hr

/-- When the two minimum edits each cost one in the read-price unit, the
least worst-case sum of acquisition and edit cost increases by exactly one. -/
theorem equal_unit_total_optimum (mask : EdgeBits) (outer : OuterBits) (price : Fin 3 → Nat)
    (h₀ : minimumCost mask (complete outer false) = some 1)
    (h₁ : minimumCost mask (complete outer true) = some 1) :
    (∃ t, RepairCorrect mask outer price t bothStates ∧
      wc (instanceFor outer price) t bothStates + 1 = cheapest price + 1) ∧
    ∀ t, RepairCorrect mask outer price t bothStates →
      cheapest price + 1 ≤ wc (instanceFor outer price) t bothStates + 1 := by
  obtain ⟨⟨i, _, hc, hw⟩, hmin⟩ := cheapest_adaptive_policy mask outer price h₀ h₁
  exact ⟨⟨readOnce i, hc, congrArg (· + 1) hw⟩,
    fun t ht => Nat.add_le_add_right (hmin t ht) 1⟩

end WitnessedDifference.PricedHiddenChordSquare
