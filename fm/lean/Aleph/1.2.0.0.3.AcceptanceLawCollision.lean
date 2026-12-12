import Aleph.«1.2.0.0.36.OccasionNameVerdict»
import Tfqm.LggrFiniteResults
import Std

/-!
# Aleph.«1.2.0.0.3.AcceptanceLawCollision»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/AcceptanceLawCollision.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.3.AcceptanceLawCollision` is a filing address.
-/


/-! Natural weights describe specified trial records. Positive mass permits
normalization. A law is its function of outcome probabilities. -/

namespace OmegaCodex.Cosmos.AcceptanceLawCollision

open OccasionNameBinding OccasionNameVerdict EncounterPerformance PartnerNameWarrant
open LggrFiniteResults

local instance (s : Bool) (h : Trial) : Decidable (tagFits s h) :=
  inferInstanceAs (Decidable (arrives s h.crossed = h.tag))

structure Preparation (A : Type) where
  records : Meas A
  positive : 0 < mass records

def pushPreparation {A B : Type} (f : A → B) (p : Preparation A) : Preparation B :=
  ⟨push f p.records, (mass_push f p.records).symm ▸ p.positive⟩

def law {A : Type} [DecidableEq A] (p : Preparation A) (a : A) : Rat :=
  (weightAt p.records a : Rat) / (mass p.records : Rat)

theorem law_nonnegative {A : Type} [DecidableEq A] (p : Preparation A) (a : A) :
    0 ≤ law p a := by
  have hn := Rat.divInt_nonneg (Int.natCast_nonneg (weightAt p.records a))
    (Int.natCast_nonneg (mass p.records))
  simpa only [law, Rat.divInt_eq_div, Rat.intCast_natCast] using hn

private theorem binary_weights (xs : Meas Bool) :
    weightAt xs false + weightAt xs true = mass xs := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with ⟨b, n⟩
    cases b <;> simp [weightAt, mass] at * <;> omega

/-- The two masses for a binary report sum to one. -/
theorem normalized_binary (p : Preparation Bool) : law p false + law p true = 1 := by
  have eq := congrArg (fun n : Nat => (n : Rat)) (binary_weights p.records)
  have nz : (mass p.records : Rat) ≠ 0 := by
    exact fun h => Nat.ne_of_gt p.positive (Rat.natCast_eq_zero_iff.mp h)
  simp only [Rat.natCast_add] at eq
  unfold law
  grind

/-- The common confirmed trial and the alternative trial have declared weights one. -/
def twoTrials (side : Bool) (alternative : Verdict) : Preparation Trial :=
  ⟨[(exemplar side .confirmed, 1), (exemplar side alternative, 1)], by change 0 < 2; decide⟩

def verdictLaw (side : Bool) (v : Verdict) : Verdict → Rat :=
  law (pushPreparation (verdict side) (twoTrials side v))

def accepted : Verdict → Bool
  | .confirmed => true
  | _ => false

def acceptanceLaw (side : Bool) (v : Verdict) : Bool → Rat :=
  law (pushPreparation (accepted ∘ verdict side) (twoTrials side v))

/-- Keep both the displayed name and the actual movement of either alternative. -/
theorem matched_histories (side : Bool) :
    (exemplar side .refuted).tag = (exemplar side .unresolved).tag ∧
    (exemplar side .refuted).crossed = (exemplar side .unresolved).crossed ∧
    ¬ tagFits side (exemplar side .refuted) ∧ ¬ tagFits side (exemplar side .unresolved) := by
  cases side <;> decide +kernel

/-- Full event probabilities on the three specified outcomes. -/
theorem three_outcome_laws (side : Bool) :
    (verdictLaw side .refuted .confirmed, verdictLaw side .refuted .refuted,
     verdictLaw side .refuted .unresolved) = (1/2, 1/2, 0) ∧
    (verdictLaw side .unresolved .confirmed, verdictLaw side .unresolved .refuted,
     verdictLaw side .unresolved .unresolved) = (1/2, 0, 1/2) := by
  cases side <;> decide +kernel

/-- Among these two promised preparations, confirmation occurs for both.
A refutation singles out the first; an unresolved outcome singles out the second. -/
theorem one_outcome_supports (side : Bool) (v : Verdict) :
    (0 < verdictLaw side .refuted v ↔ v ≠ .unresolved) ∧
    (0 < verdictLaw side .unresolved v ↔ v ≠ .refuted) := by
  cases side <;> cases v <;> decide +kernel

theorem both_bernoulli_half (side b : Bool) :
    acceptanceLaw side .refuted b = 1/2 ∧ acceptanceLaw side .unresolved b = 1/2 := by
  cases side <;> cases b <;> decide +kernel

theorem acceptance_collision (side : Bool) :
    acceptanceLaw side .refuted = acceptanceLaw side .unresolved := by
  funext b
  exact (both_bernoulli_half side b).1.trans (both_bernoulli_half side b).2.symm

/-- Any common downstream construction whose preparation input is this binary law
has the same output. For a stochastic experiment the output here is its law. -/
theorem downstream_collision {Y : Type u} (side : Bool) (f : (Bool → Rat) → Y) :
    f (acceptanceLaw side .refuted) = f (acceptanceLaw side .unresolved) :=
  congrArg f (acceptance_collision side)

def verdictTV (p q : Verdict → Rat) : Rat :=
  ((p .confirmed - q .confirmed).abs + (p .refuted - q .refuted).abs +
    (p .unresolved - q .unresolved).abs) / 2

def binaryTV (p q : Bool → Rat) : Rat :=
  ((p false - q false).abs + (p true - q true).abs) / 2

theorem lost_variation (side : Bool) :
    verdictTV (verdictLaw side .refuted) (verdictLaw side .unresolved) = 1/2 ∧
    binaryTV (acceptanceLaw side .refuted) (acceptanceLaw side .unresolved) = 0 := by
  cases side <;> decide +kernel

/-- The straight and exchanged blind crossings are both compatible. Giving the
false one zero mass yields probability one while the speaker still lacks warrant. -/
theorem probability_one_without_warrant (scope : Nat) (side : Bool) :
    let h : Trial := ⟨false, false, occupant speakers (!side)⟩
    let wrong := exemplar side .unresolved
    let p : Preparation Trial := ⟨[(h,1),(wrong,0)], by change 0 < 1; decide⟩
    law (pushPreparation (fun k => decide (arrives side k.crossed = k.tag)) p) true = 1 ∧
      view scope side wrong = view scope side h ∧ ¬ tagFits side wrong ∧
      ¬ WarrantsAt (view scope side) (tagFits side) h := by
  intro h wrong p
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases side <;> decide +kernel
  · cases side <;> decide +kernel
  · intro w
    have vis := ((warrants_binding_iff ..).mp w).1
    exact Bool.noConfusion vis

end OmegaCodex.Cosmos.AcceptanceLawCollision
