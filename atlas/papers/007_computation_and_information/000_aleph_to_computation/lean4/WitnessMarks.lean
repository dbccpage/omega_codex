import Computation.WitnessedDifferenceErasure

namespace ComputationReview.WitnessMarks
open OmegaCodex.Computation.WitnessedDifferenceErasure

/-- One coordinate for every occurrence of a report, including duplicates. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem count_prefix (a b : Bool) (w : List Bool) (ws : List (List Bool)) :
    (ws.map (a :: ·)).count (b :: w) = if a = b then ws.count w else 0 := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    cases a <;> cases b <;> simp_all [List.count_cons, beq_iff_eq]

theorem words_count (n : Nat) (w : List Bool) :
    (words n).count w = if w.length = n then 1 else 0 := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    cases w with
    | nil =>
      have noEmpty (bit : Bool) (ws : List (List Bool)) :
          (ws.map (bit :: ·)).count [] = 0 := by
        induction ws with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.count_cons_of_ne]
          · exact ih
          · intro impossible
            cases impossible
      simp only [words, List.count_append, noEmpty, Nat.zero_add]
      rfl
    | cons b w =>
      cases b <;> simp only [words, List.count_append, count_prefix, ih, Bool.false_eq_true,
        Bool.true_eq_false, if_true, if_false, Nat.add_zero, Nat.zero_add, List.length_cons,
        Nat.add_right_cancel_iff]

def markedBit (r : α → Bool) (q : Report α) (s : Bool) : Bool :=
  r q.anchor != r (if s then q.right else q.left)

theorem markedBit_spec (r : α → Bool) (q : Report α) (s : Bool) :
    markedBit r q s = true ↔ Marked r q s := by
  cases s <;> simp [markedBit, Marked]

def fits (r : α → Bool) : List (Report α) → List Bool → Bool
  | [], [] => true
  | q :: qs, s :: ss => markedBit r q s && fits r qs ss
  | _, _ => false

def markedCount (r : α → Bool) (qs : List (Report α)) : Nat :=
  ((words qs.length).filter (fits r qs)).length

def bothEnds (r : α → Bool) (q : Report α) := markedBit r q false && markedBit r q true

def compatible (r : α → Bool) (qs : List (Report α)) : Bool :=
  qs.all (fun q => markedBit r q false || markedBit r q true)

theorem compatible_spec (r : α → Bool) (qs : List (Report α)) :
    compatible r qs = true ↔ AllMixed r qs := by
  simp [compatible, List.all_eq_true, AllMixed, Mixed, markedBit]

private theorem branch_count (s : Bool) (r : α → Bool) (q : Report α) (qs : List (Report α)) :
    (((words qs.length).map (s :: ·)).filter (fits r (q :: qs))).length =
      if markedBit r q s then markedCount r qs else 0 := by
  rw [List.filter_map]
  cases h : markedBit r q s with
  | false =>
    have rejected (ws : List (List Bool)) : (ws.filter (fun _ => false)).length = 0 := by
      induction ws with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp only [Function.comp_def, fits, h, Bool.false_and, List.length_map, rejected,
      Bool.false_eq_true, if_false]
  | true => simp only [Function.comp_def, fits, h, Bool.true_and, List.length_map, if_true, markedCount]

theorem marked_count_cons (r : α → Bool) (q : Report α) (qs : List (Report α)) :
    markedCount r (q :: qs) =
      (if markedBit r q false then markedCount r qs else 0) +
      (if markedBit r q true then markedCount r qs else 0) := by
  change (((words (q :: qs).length).filter (fits r (q :: qs))).length) = _
  simp only [List.length_cons, words, List.filter_append, List.length_append]
  rw [branch_count, branch_count]

theorem marked_fiber (r : α → Bool) (qs : List (Report α)) :
    markedCount r qs = if compatible r qs then 2 ^ qs.countP (bothEnds r) else 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hcons : compatible r (q :: qs) = ((markedBit r q false || markedBit r q true) && compatible r qs) := rfl
    rw [marked_count_cons, ih, hcons]
    cases h₀ : markedBit r q false <;> cases h₁ : markedBit r q true <;>
      cases tail : compatible r qs <;>
      simp [h₀, h₁, bothEnds, Nat.pow_succ, Nat.mul_two]

theorem marked_positive (r : α → Bool) (qs : List (Report α)) :
    0 < markedCount r qs ↔ AllMixed r qs := by
  rw [marked_fiber, ← compatible_spec]
  cases compatible r qs <;> simp [Nat.two_pow_pos]

theorem flip_markedBit (r : α → Bool) (q : Report α) (s : Bool) :
    markedBit (fun x => !(r x)) q s = markedBit r q s := by
  have flip (a b : Bool) : ((!a) != (!b)) = (a != b) := by cases a <;> cases b <;> rfl
  exact flip _ _

theorem flip_marked_count (r : α → Bool) (qs : List (Report α)) :
    markedCount (fun x => !(r x)) qs = markedCount r qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [marked_count_cons, flip_markedBit, ih]

/-- Sum over all binary interiors of width n in a fixed boundary frame. -/
def cubeSum : Nat → (List Bool → Nat) → Nat
  | 0, score => score []
  | n + 1, score =>
    cubeSum n (fun xs => score (false :: xs)) + cubeSum n (fun xs => score (true :: xs))

theorem cube_sum_flip (n : Nat) (score : List Bool → Nat) :
    cubeSum n (fun xs => score (xs.map Bool.not)) = cubeSum n score := by
  induction n generalizing score with
  | zero => rfl
  | succ n ih =>
    change cubeSum n (fun xs => score (true :: xs.map Bool.not)) +
      cubeSum n (fun xs => score (false :: xs.map Bool.not)) = _
    rw [ih (fun xs => score (true :: xs)), ih (fun xs => score (false :: xs))]
    exact Nat.add_comm _ _

theorem boundary_count_flip (n : Nat) (score : List Bool → List Bool → Nat)
    (hs : ∀ b xs, score (b.map Bool.not) (xs.map Bool.not) = score b xs) (b : List Bool) :
    cubeSum n (score (b.map Bool.not)) = cubeSum n (score b) := by
  rw [← cube_sum_flip n (score (b.map Bool.not))]
  simp only [hs]

def sixRows : List (Report Nat) := fanoPatch 0 1 2 3 4 5 6

def interiorRows (pole : Bool) : List (List Bool) :=
  (words 4).map (fun inside => [pole, pole, pole] ++ inside)

def markCounts (pole : Bool) : List Nat :=
  (interiorRows pole).map fun env => markedCount (evalList env) sixRows

theorem punctured_fano_weights (pole : Bool) :
    let counts := markCounts pole
    counts.count 0 = 11 ∧ counts.count 8 = 4 ∧ counts.count 64 = 1 ∧ counts.sum = 96 := by
  cases pole <;> decide

theorem repeated_same_ports (n : Nat) :
    markedCount id (List.replicate n (⟨false,true,true⟩ : Report Bool)) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, marked_count_cons, markedBit, ih, Nat.pow_succ, Nat.mul_two]

def portIndex : MonoPort Unit → Nat
  | .lit (_, true) => 0
  | .lit (_, false) => 1
  | .dup _ i => 2 + i.val
  | .fano _ i => 4 + i.val

def repeatTriple : OmegaCodex.Computation.SATGraphGadgets.Triple Unit :=
  (((),true),((),true),((),false))

def singleBlock : List (Report (MonoPort Unit)) :=
  ⟨.lit ((),true), .lit ((),true), .lit ((),false)⟩ :: negGadget ()

def compiledWeights (rows : List (Report (MonoPort Unit))) (pole : Bool) : List Nat :=
  (words 7).map fun tail =>
    let r := fun q => evalList (pole :: tail) (portIndex q)
    if compatible r rows then 2 ^ rows.countP (bothEnds r) else 0

theorem compiled_weights_spec (rows : List (Report (MonoPort Unit))) (pole : Bool) :
    compiledWeights rows pole =
      (words 7).map (fun tail => markedCount (fun q => evalList (pole :: tail) (portIndex q)) rows) := by
  unfold compiledWeights
  apply List.map_congr_left
  intro tail _
  exact (marked_fiber _ _).symm

theorem repeated_gadget_truth (r : MonoPort Unit → Bool) :
    AllMixed r (signedToMonotone [repeatTriple]) ↔ AllMixed r singleBlock := by
  change AllMixed r (_ :: ((negGadget () ++ negGadget () ++ negGadget ()) ++ [])) ↔ _
  simp [AllMixed, singleBlock, repeatTriple]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem repeated_gadget_counts (pole : Bool) :
    let full := signedToMonotone [repeatTriple]
    let left := compiledWeights full pole
    let right := compiledWeights singleBlock pole
    full.length = 22 ∧ singleBlock.length = 8 ∧
    left.count 0 = 123 ∧ right.count 0 = 123 ∧
    left.count 262144 = 1 ∧ left.count 512 = 4 ∧ left.sum = 264192 ∧
    right.count 64 = 1 ∧ right.count 8 = 4 ∧ right.sum = 96 := by
  cases pole <;> decide

def dominates (r best : α → Bool) (qs : List (Report α)) : Bool :=
  qs.all fun q => [false,true].all fun s => !(markedBit r q s) || markedBit best q s

theorem fits_compatible (r : α → Bool) (qs : List (Report α)) (ss : List Bool) :
    fits r qs ss = true → compatible r qs = true := by
  induction qs generalizing ss with
  | nil => simp [compatible]
  | cons q qs ih =>
    cases ss with
    | nil => simp [fits]
    | cons s ss =>
      intro h
      have pair := Bool.and_eq_true_iff.mp h
      change ((markedBit r q false || markedBit r q true) && compatible r qs) = true
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, ih ss pair.2⟩
      cases s <;> simp_all

theorem fits_transfer (r best : α → Bool) (qs : List (Report α)) (ss : List Bool)
    (h : dominates r best qs = true) (yes : fits r qs ss = true) : fits best qs ss = true := by
  induction qs generalizing ss with
  | nil => cases ss <;> exact yes
  | cons q qs ih =>
    cases ss with
    | nil => exact yes
    | cons s ss =>
      change (_ && _) = true at h yes ⊢
      obtain ⟨hrow, htail⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hit, rest⟩ := Bool.and_eq_true_iff.mp yes
      refine Bool.and_eq_true_iff.mpr ⟨?_, ih ss htail rest⟩
      have hs := List.all_eq_true.mp hrow s (by cases s <;> simp)
      simpa [hit] using hs

def fullRows := signedToMonotone [repeatTriple]

def portReadout (env : List Bool) : MonoPort Unit → Bool :=
  fun q => evalList env (portIndex q)

def oppositeTail (p : Bool) : List Bool := [!p,p,p,!p,!p,!p,!p]

private theorem all_dominated (p : Bool) (full : Bool) :
    let rows := if full then fullRows else singleBlock
    (words 7).all fun tail =>
      !(compatible (portReadout (p :: tail)) rows) ||
        dominates (portReadout (p :: tail)) (portReadout (p :: oppositeTail p)) rows := by
  cases p <;> cases full <;> decide

theorem union_iff (p full : Bool) (ss : List Bool) :
    let rows := if full then fullRows else singleBlock
    (∃ t ∈ words 7, fits (portReadout (p :: t)) rows ss = true) ↔
      fits (portReadout (p :: oppositeTail p)) rows ss = true := by
  dsimp only
  constructor
  · rintro ⟨t, ht, yes⟩
    have h := List.all_eq_true.mp (all_dominated p full) t ht
    have ok := fits_compatible _ _ _ yes
    simp only [ok, Bool.not_true, Bool.false_or] at h
    exact fits_transfer _ _ _ _ h yes
  · intro yes
    exact ⟨oppositeTail p, by cases p <;> decide, yes⟩

theorem distinct_strings_at_pole (p : Bool) :
    markedCount (portReadout (p :: oppositeTail p)) fullRows = 262144 ∧
    markedCount (portReadout (p :: oppositeTail p)) singleBlock = 64 := by
  simp only [marked_fiber]
  cases p <;> decide

/-- Fixed reference zero, positive literal x twice, flags for the suffix of length one and two. -/
def repeatedLiteralFlags (x f₀ f₁ : Bool) : Bool :=
  mixedBit x false (!f₀) && mixedBit x f₀ (!f₁) && mixedBit f₁ false false

theorem repeated_literal_flags (x f₀ f₁ : Bool) :
    repeatedLiteralFlags x f₀ f₁ = (x && f₁) := by
  cases x <;> cases f₀ <;> cases f₁ <;> decide

end ComputationReview.WitnessMarks
