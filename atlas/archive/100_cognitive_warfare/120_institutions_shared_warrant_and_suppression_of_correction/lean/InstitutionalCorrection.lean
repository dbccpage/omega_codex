/-!
# InstitutionalCorrection (Paper 011, 2026-11-15)

Core Lean 4.35.0 formalization of multi-observer composition, shared ancestry,
coordinated false agreement, partial correspondence loss, asymmetric review
burdens, and suppression vs. retention of dissent/correction.

Serves as the structural formalization companion to sealed Paper 002 (§§6.2-6.5)
without modifying sealed files.
No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace InstitutionalCorrection

/-! ## 1. Shared ancestry adds no kernel refinement -/

def repeatReport {H R : Type} (r : H → R) : Nat → H → List R
  | 0, _ => []
  | n + 1, h => r h :: repeatReport r n h

private theorem repeatReport_succ {H R : Type} (r : H → R) (n : Nat) (h : H) :
    repeatReport r (n + 1) h = r h :: repeatReport r n h := rfl

theorem shared_ancestry_same_kernel {H R : Type} (r : H → R) :
    ∀ k : Nat, ∀ h1 h2 : H,
      repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 ↔ r h1 = r h2
  | 0, _, _ => by simp [repeatReport]
  | k + 1, h1, h2 => by
      have ih := shared_ancestry_same_kernel r k h1 h2
      rw [repeatReport_succ r (k + 1) h1, repeatReport_succ r (k + 1) h2, List.cons.injEq]
      exact ⟨fun h => h.1, fun hr => ⟨hr, ih.mpr hr⟩⟩

theorem duplicated_witnesses_cannot_resolve_split_fiber {H R B : Type}
    (r : H → R) (q : H → B) (k : Nat) (h1 h2 : H)
    (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    ¬ ∃ g : List R → B, ∀ h : H, g (repeatReport r (k + 1) h) = q h := by
  rintro ⟨g, hg⟩
  have hRep : repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 :=
    (shared_ancestry_same_kernel r k h1 h2).mpr hr
  have e1 := hg h1
  have e2 := hg h2
  rw [hRep] at e1
  rw [e1] at e2
  exact hq e2

/-! ## 2. Coordinated false agreement: zero internal contradiction != truth -/

abbrev ObsId := Fin 3

/-- Three colluding or jointly corrupted local witnesses emitting `false`
when the actual world bit is `true`. -/
def colludingReport (_i : ObsId) (w : Bool) : Bool := !w

def pairwiseDisagreements (w : Bool) : Nat :=
  let pairs : List (ObsId × ObsId) :=
    [(⟨0, by decide⟩, ⟨1, by decide⟩),
     (⟨0, by decide⟩, ⟨2, by decide⟩),
     (⟨1, by decide⟩, ⟨2, by decide⟩)]
  pairs.foldl (fun acc p => if colludingReport p.1 w != colludingReport p.2 w then acc + 1 else acc) 0

def independentProbe (w : Bool) : Bool := w

theorem zero_internal_disagreement_with_all_wrong :
    ∀ w : Bool,
      pairwiseDisagreements w = 0 ∧
      (∀ i : ObsId, colludingReport i w ≠ w) := by
  intro w
  refine ⟨?_, ?_⟩
  · cases w <;> decide
  · intro i
    cases w <;> simp [colludingReport]

theorem external_probe_breaks_false_consensus (w : Bool) :
    ∀ i : ObsId, independentProbe w ≠ colludingReport i w := by
  intro i
  cases w <;> simp [independentProbe, colludingReport]

/-! ## 3. Composition of locally sound stages across partial correspondence -/

abbrev State4 := Fin 4

def globalTarget4 : State4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

/-- Stage A's local obligation query (`parity` bit: 0,2 vs 1,3), distinct from `globalTarget4`. -/
def localTargetA (s : State4) : Bool := decide (s.1 % 2 = 1)

/-- Stage A retains parity (`0,2` vs `1,3`), which suffices for `localTargetA`. -/
def stageA : State4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true

/-- Stage B forwards Stage A's bit and preserves Stage A's equality (`stageB_preserves_input`). -/
def stageB (x : Bool) : Bool := x

/-- Retaining the suppressed high bit restores separability for `globalTarget4`. -/
def highBitObs (s : State4) : Bool := decide (2 ≤ s.1)

def jointStageReport (s : State4) : Bool × Bool := (stageB (stageA s), highBitObs s)

theorem local_stages_sound_yet_composed_fails_global :
    (∀ s1 s2 : State4, stageA s1 = stageA s2 → localTargetA s1 = localTargetA s2) ∧
    (∀ b1 b2 : Bool, stageB b1 = stageB b2 → b1 = b2) ∧
    (localTargetA ⟨0, by decide⟩ = localTargetA ⟨2, by decide⟩) ∧
    (stageB (stageA ⟨0, by decide⟩) = stageB (stageA ⟨2, by decide⟩) ∧
     globalTarget4 ⟨0, by decide⟩ ≠ globalTarget4 ⟨2, by decide⟩) := by
  decide

theorem joint_refinement_recovers_global :
    ∀ s1 s2 : State4, jointStageReport s1 = jointStageReport s2 → globalTarget4 s1 = globalTarget4 s2 := by
  decide

#print axioms joint_refinement_recovers_global

/-! ## 4. Asymmetric review burdens & suppression of correction vs. retained dissent -/

structure ReviewPolicy where
  incumbentThreshold : Nat
  challengerThreshold : Nat
  retainDissent : Bool
  deriving DecidableEq, Repr

def passesIncumbent (p : ReviewPolicy) (evidence : Nat) : Bool :=
  decide (evidence ≥ p.incumbentThreshold)

def passesChallenger (p : ReviewPolicy) (evidence : Nat) : Bool :=
  decide (evidence ≥ p.challengerThreshold)

theorem asymmetric_burden_blocks_matched_challenge
    (p : ReviewPolicy) (e : Nat)
    (hInc : p.incumbentThreshold ≤ e) (hChal : e < p.challengerThreshold) :
    passesIncumbent p e = true ∧ passesChallenger p e = false := by
  simp only [passesIncumbent, passesChallenger, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨hInc, Nat.not_le_of_gt hChal⟩

def recordChallenge (retain : Bool) (archive : List Nat) (witness : Nat) : List Nat :=
  if retain then witness :: archive else archive

def reopenAvailable (archive : List Nat) (witness : Nat) : Bool :=
  archive.contains witness

theorem suppression_prevents_reopen (archive : List Nat) (w : Nat)
    (hAbsent : archive.contains w = false) :
    reopenAvailable (recordChallenge false archive w) w = false := by
  simp only [recordChallenge, reopenAvailable, Bool.false_eq_true, ↓reduceIte]
  exact hAbsent

theorem retained_dissent_enables_reopen (archive : List Nat) (w : Nat) :
    reopenAvailable (recordChallenge true archive w) w = true := by
  simp [recordChallenge, reopenAvailable]

#print axioms shared_ancestry_same_kernel
#print axioms duplicated_witnesses_cannot_resolve_split_fiber
#print axioms zero_internal_disagreement_with_all_wrong
#print axioms external_probe_breaks_false_consensus
#print axioms local_stages_sound_yet_composed_fails_global
#print axioms asymmetric_burden_blocks_matched_challenge
#print axioms suppression_prevents_reopen
#print axioms retained_dissent_enables_reopen

end InstitutionalCorrection
