import FromU0ToComputation.IrreducibilityAndHierarchy
import FromU0ToComputation.MultiwayCausalInvariance

namespace ComputationReview
namespace Prediction

open FromU0ToComputation.IrreducibilityAndHierarchy

/-- A deterministic finite decision tree reading one addressed cell per query. -/
inductive Reader where
  | answer (value : Bool)
  | ask (address : Int) (onFalse onTrue : Reader)

def Reader.eval : Reader → Tape → Bool
  | .answer b, _ => b
  | .ask i l r, s => if s i then r.eval s else l.eval s

def Reader.trace : Reader → Tape → List Int
  | .answer _, _ => []
  | .ask i l r, s => i :: (if s i then r.trace s else l.trace s)

theorem agree_on_trace (p : Reader) (s t : Tape)
    (h : ∀ j ∈ p.trace s, s j = t j) : p.eval s = p.eval t := by
  induction p with
  | answer b => rfl
  | ask i l r hl hr =>
    have hi := h i (by simp [Reader.trace])
    cases hs : s i <;> simp [Reader.trace, hs] at h
    · simpa [Reader.eval, hs, ← hi] using hl h.2
    · simpa [Reader.eval, hs, ← hi] using hr h.2

def toggle (s : Tape) (j : Int) : Tape := fun k => if k = j then !(s k) else s k

theorem sensitive_address_is_read (p : Reader) (s : Tape) (j : Int)
    (h : p.eval s ≠ p.eval (toggle s j)) : j ∈ p.trace s := by
  by_cases present : j ∈ p.trace s
  · exact present
  · exfalso
    apply h
    apply agree_on_trace
    intro k hk
    have hkj : k ≠ j := fun eq => present (eq ▸ hk)
    simp [toggle, hkj]

/-- The same reader must answer correctly on every integer tape, with no advice about the input. -/
theorem rule90_dyadic_reads_both (k : Nat) (i : Int) (p : Reader)
    (correct : ∀ s : Tape, p.eval s = caIter rule90Step (2 ^ k) s i) (s : Tape) :
    i - Int.ofNat (2 ^ k) ∈ p.trace s ∧ i + Int.ofNat (2 ^ k) ∈ p.trace s := by
  let d : Int := Int.ofNat (2 ^ k)
  have pos : (0 : Nat) < 2 ^ k := Nat.pow_pos (by decide)
  have hd : 0 < d := Int.ofNat_lt.mpr pos
  have ne : i - d ≠ i + d := by omega
  have formula (t : Tape) : p.eval t = xor (t (i-d)) (t (i+d)) :=
    (correct t).trans (rule90_dyadic_shortcut k t i)
  change i-d ∈ p.trace s ∧ i+d ∈ p.trace s
  constructor
  · apply sensitive_address_is_read
    rw [formula, formula]
    simp only [toggle, if_neg ne.symm]
    cases s (i-d) <;> cases s (i+d) <;> decide
  · apply sensitive_address_is_read
    rw [formula, formula]
    simp only [toggle, if_neg ne]
    cases s (i-d) <;> cases s (i+d) <;> decide

private theorem two_mem_length {x y : Int} (t : List Int) (h : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) :
    2 ≤ t.length := by
  cases t with
  | nil => simp at hx
  | cons a tail =>
    cases tail with
    | nil => simp at hx hy; exact False.elim (h (hx.trans hy.symm))
    | cons => simp

def xorReader (left right : Int) : Reader :=
  .ask left (.ask right (.answer false) (.answer true)) (.ask right (.answer true) (.answer false))

/-- Sharp per-input query cost for one cell, for every power-of-two time. -/
theorem rule90_dyadic_query_optimum (k : Nat) (i : Int) :
    (∃ p : Reader, ∀ s : Tape, p.eval s = caIter rule90Step (2^k) s i ∧ (p.trace s).length = 2) ∧
    (∀ p : Reader, (∀ s : Tape, p.eval s = caIter rule90Step (2^k) s i) →
      ∀ s : Tape, 2 ≤ (p.trace s).length) := by
  let d := Int.ofNat (2^k)
  constructor
  · refine ⟨xorReader (i-d) (i+d), fun s => ?_⟩
    rw [rule90_dyadic_shortcut]
    change (xorReader (i-d) (i+d)).eval s = xor (s (i-d)) (s (i+d)) ∧ _
    cases hl : s (i-d) <;> cases hr : s (i+d) <;> simp [xorReader, Reader.eval, Reader.trace, hl, hr]
  · intro p correct s
    have hd : 0 < d := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
    have h := rule90_dyadic_reads_both k i p correct s
    exact two_mem_length (x := i-d) (y := i+d) _ (by omega) h.1 h.2

theorem ring8_four_needs_no_input (s : Fin 8 → Bool) (i : Fin 8) :
    rule90Fin8Iter 4 s i = false := by
  rw [rule90Fin8_shortcut_4]
  cases s ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ <;> rfl

end Prediction

namespace History
open FromU0ToComputation.MultiwayCausalInvariance

variable {S L : Type} {M : MultiwaySys S L}

def charge (price : S → L → Nat) : {s t : S} → MPath M s t → Nat
  | _, _, .nil _ => 0
  | s, _, .cons a _ rest => price s a + charge price rest

def BalancedSquares (M : MultiwaySys S L) (price : S → L → Nat) : Prop :=
  ∀ s a b x y z, M.apply a s = some x → M.apply b s = some y → M.indep a b →
    M.apply b x = some z → M.apply a y = some z →
    price s a + price x b = price s b + price y a

theorem charge_respects_history_iff (price : S → L → Nat) :
    (∀ {s t : S} (p q : MPath M s t), HistoryEqv M p q → charge price p = charge price q)
      ↔ BalancedSquares M price := by
  constructor
  · intro respects s a b x y z ha hb hi hb' ha'
    have eq := respects _ _ (.swap ha hb hi hb' ha' (.nil z))
    simpa [charge] using eq
  · intro balanced s t p q he
    induction he with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
    | cons_cong _ _ _ ih => simp [charge, ih]
    | swap ha hb hi hb' ha' tail =>
      have eq := balanced _ _ _ _ _ _ ha hb hi hb' ha'
      simp only [charge, ← Nat.add_assoc, eq]

end History

namespace RuleStages

/-- All schedules of at most the given length over labels 0 through cap, including the empty one. -/
def schedules (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [] :: (List.range (cap + 1)).flatMap (fun a => (schedules cap n).map (a :: ·))

theorem mem_schedules (cap depth : Nat) (w : List Nat) :
    w ∈ schedules cap depth ↔ w.length ≤ depth ∧ ∀ a ∈ w, a ≤ cap := by
  induction depth generalizing w with
  | zero => cases w <;> simp [schedules]
  | succ d ih =>
    cases w with
    | nil => simp [schedules]
    | cons a t =>
      simp [schedules, List.mem_flatMap, List.mem_map, ih, Nat.lt_succ_iff]
      exact and_left_comm

/-- The stage enumerates all rule and seed codes up to B and all B-bounded schedules. -/
def InStage (B rule seed : Nat) (schedule : List Nat) : Prop :=
  rule ∈ List.range (B+1) ∧ seed ∈ List.range (B+1) ∧ schedule ∈ schedules B B

theorem inStage_iff (B rule seed : Nat) (w : List Nat) :
    InStage B rule seed w ↔ rule ≤ B ∧ seed ≤ B ∧ w.length ≤ B ∧ ∀ a ∈ w, a ≤ B := by
  simp [InStage, mem_schedules, Nat.lt_succ_iff]

theorem finite_description_covered (rule seed : Nat) (w : List Nat) :
    ∃ B, InStage B rule seed w := by
  have bounded : ∃ b, ∀ a ∈ w, a ≤ b := by
    induction w with
    | nil => exact ⟨0, by simp⟩
    | cons a as ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨max a b, by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (hb x h) (Nat.le_max_right _ _)⟩
  obtain ⟨b, hb⟩ := bounded
  refine ⟨max (max rule seed) (max w.length b), (inStage_iff ..).mpr ⟨by omega, by omega, by omega, ?_⟩⟩
  intro x hx
  have := hb x hx
  omega

def run {S : Type} (step : Nat → Nat → S → Option S) (rule : Nat) (s : S) :
    List Nat → Option S
  | [] => some s
  | a :: tail => (step rule a s).bind (fun next => run step rule next tail)

/-- Reachability on the supplied coding equals reachability at some finite stage. -/
theorem finite_run_coverage {S : Type} (seedOf : Nat → S) (step : Nat → Nat → S → Option S)
    (y : S) :
    (∃ rule seed w, run step rule (seedOf seed) w = some y) ↔
    ∃ B rule seed w, InStage B rule seed w ∧ run step rule (seedOf seed) w = some y := by
  constructor
  · rintro ⟨rule, seed, w, h⟩
    obtain ⟨B, hB⟩ := finite_description_covered rule seed w
    exact ⟨B, rule, seed, w, hB, h⟩
  · rintro ⟨_, rule, seed, w, _, h⟩
    exact ⟨rule, seed, w, h⟩

theorem next_rule_outside (B : Nat) : ¬ InStage B (B+1) 0 [] := by
  simp [inStage_iff]

theorem stage_mono {B C rule seed : Nat} {w : List Nat} (le : B ≤ C)
    (h : InStage B rule seed w) : InStage C rule seed w := by
  obtain ⟨hr, hs, hw, ha⟩ := (inStage_iff ..).mp h
  exact (inStage_iff ..).mpr ⟨Nat.le_trans hr le, Nat.le_trans hs le, Nat.le_trans hw le, fun a h => Nat.le_trans (ha a h) le⟩

/-- Complete schedule coverage is compatible with a dictionary that never reaches true. -/
theorem inert_dictionary_misses_true (rule seed : Nat) (w : List Nat) :
    run (S := Bool) (fun _ _ _ => none) rule ((fun _ : Nat => false) seed) w ≠ some true := by
  cases w <;> simp [run]

end RuleStages
end ComputationReview
