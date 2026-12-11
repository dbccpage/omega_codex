/-!
Aleph, with full names.

Read the numbered definitions in order. This file imports only Lean's default
prelude. The operations introduced with "variable" are supplied parameters.

Scope of this first version:
* Mark is the one-value bare example. Admission is separately supplied.
* Reports and needs take values in one supplied Value type.
* A compression is postprocessing that preserves the declared sameness.
  No size or cost has been introduced, so "compression" does not yet assert
  that an encoding is shorter.
* A refinement below stays within Value. A new value type is a later extension.
* A repair resolves one witnessed pair. No generator or global decoder is assumed.

Validation: independently source-reviewed and compiler-checked in the official
Lean Playground with Lean 4.36.0 on 2026-12-11. No errors or warnings. The six
general theorems and three example declarations below have no axiom dependencies.
-/

namespace AlephWords

-- 1. A bare mark is present, with no payload.
def Mark : Type := Unit

-- 2. The bare relation requires nothing of either mark.
def relation : Mark → Mark → Prop := fun _ _ => True

section Calculus

-- These are names for supplied types, not generated objects.
variable {Admission : Type}
variable {Value : Type}
variable {ComparisonResult : Type}

-- 3. Comparison takes two values and returns a comparison result.
variable (comparison : Value → Value → ComparisonResult)

-- 4. Sameness is a proposition about a comparison result.
variable (sameness : ComparisonResult → Prop)

-- Reports and needs are separate maps from the same admissions.
variable (report : Admission → Value)
variable (need : Admission → Value)

-- 5. An obstruction has same reports and non-same needs.
def obstruction (left right : Admission) : Prop :=
  sameness (comparison (report left) (report right)) ∧
  ¬ sameness (comparison (need left) (need right))

-- This optional law will make obstruction irreflexive.
def reflexiveSameness : Prop :=
  ∀ value, sameness (comparison value value)

-- 6. An encoder is a supplied function acting on reported values.
variable (encoder : Value → Value)

-- 7. A decoder is a supplied function attempting to recover required values.
variable (decoder : Value → Value)

-- This is a law for a function; an arbitrary function need not satisfy it.
def preservesSameness (operation : Value → Value) : Prop :=
  ∀ left right, sameness (comparison left right) →
    sameness (comparison (operation left) (operation right))

-- Exact recovery is a separate condition on a candidate decoder.
def recoversNeed : Prop :=
  ∀ admission, decoder (report admission) = need admission

-- An admissible successful decoding satisfies both conditions.
def decoding : Prop :=
  preservesSameness comparison sameness decoder ∧
  recoversNeed report need decoder

-- 8. Compression produces another report from the existing report.
-- Its caller must supply evidence that the encoder preserves sameness.
def compression
    (_preserves : preservesSameness comparison sameness encoder) :
    Admission → Value :=
  fun admission => encoder (report admission)

-- 9a. Removal records which admissions remain, and excludes this pair.
-- It imposes no policy about which other admissions must be retained.
structure Removal (left right : Admission) where
  retained : Admission → Prop
  pairExcluded : ¬ (retained left ∧ retained right)

-- 9b. Refinement supplies a report separating this pair.
-- The old report is recoverable by a sameness-preserving forgetting map.
structure Refinement
    (comparison : Value → Value → ComparisonResult)
    (sameness : ComparisonResult → Prop)
    (report : Admission → Value)
    (left right : Admission) where
  refinedReport : Admission → Value
  forget : Value → Value
  forgetPreserves : preservesSameness comparison sameness forget
  oldReportRecovered : ∀ admission, forget (refinedReport admission) = report admission
  pairSeparated : ¬ sameness (comparison (refinedReport left) (refinedReport right))

-- 9c. A repair carries an actual original witness and one of the two moves.
inductive Repair
    (comparison : Value → Value → ComparisonResult)
    (sameness : ComparisonResult → Prop)
    (report : Admission → Value)
    (need : Admission → Value)
    (left right : Admission) : Type where
  | remove
      (witness : obstruction comparison sameness report need left right)
      (removal : Removal left right)
  | build
      (witness : obstruction comparison sameness report need left right)
      (refinement : Refinement comparison sameness report left right)

-- The definitions end here. The following proofs explain their consequences.

theorem relationHolds (left right : Mark) : relation left right :=
  True.intro

theorem obstructionIsIrreflexive
    (reflexive : reflexiveSameness comparison sameness)
    (admission : Admission) :
    ¬ obstruction comparison sameness report need admission admission :=
  fun witness => witness.2 (reflexive (need admission))

theorem compressionPreservesObstruction
    (preserves : preservesSameness comparison sameness encoder)
    {left right : Admission}
    (witness : obstruction comparison sameness report need left right) :
    obstruction comparison sameness
      (compression comparison sameness report encoder preserves) need left right :=
  ⟨preserves (report left) (report right) witness.1, witness.2⟩

theorem obstructionBlocksDecoding
    {left right : Admission}
    (witness : obstruction comparison sameness report need left right) :
    ¬ decoding comparison sameness report need decoder := by
  intro successful
  have sameAnswers :=
    successful.1 (report left) (report right) witness.1
  have recoveredLeft := successful.2 left
  have recoveredRight := successful.2 right
  rw [recoveredLeft, recoveredRight] at sameAnswers
  exact witness.2 sameAnswers

theorem refinementRemovesThisObstruction
    {left right : Admission}
    (refinement : Refinement comparison sameness report left right) :
    ¬ obstruction comparison sameness refinement.refinedReport need left right :=
  fun witness => refinement.pairSeparated witness.1

theorem removalExcludesThisWitness
    {left right : Admission}
    (removal : Removal left right) :
    ¬ (removal.retained left ∧ removal.retained right ∧
       obstruction comparison sameness report need left right) :=
  fun retainedWitness => removal.pairExcluded ⟨retainedWitness.1, retainedWitness.2.1⟩

end Calculus

-- One finite illustration. Bool supplies two possible admissions and values.
-- This example does not derive Bool from Mark.
namespace Illustration

def comparison (left right : Bool) : Prop := left = right

def sameness (result : Prop) : Prop := result

def report (_admission : Bool) : Bool := false

def need (admission : Bool) : Bool := admission

theorem witness : obstruction comparison sameness report need false true :=
  ⟨rfl, by change (false : Bool) ≠ true; decide⟩

def buildRepair : Repair comparison sameness report need false true :=
  .build witness
    { refinedReport := fun admission => admission
      forget := fun _value => false
      forgetPreserves := fun _left _right _same => rfl
      oldReportRecovered := fun _admission => rfl
      pairSeparated := by change (false : Bool) ≠ true; decide }

def removeRepair : Repair comparison sameness report need false true :=
  .remove witness
    { retained := fun admission => admission = true
      pairExcluded := fun retainedPair =>
        (by decide : ¬ ((false : Bool) = true)) retainedPair.1 }

end Illustration

end AlephWords

-- Reproduce the axiom-dependency checks.
#print axioms AlephWords.relationHolds
#print axioms AlephWords.obstructionIsIrreflexive
#print axioms AlephWords.compressionPreservesObstruction
#print axioms AlephWords.obstructionBlocksDecoding
#print axioms AlephWords.refinementRemovesThisObstruction
#print axioms AlephWords.removalExcludesThisWitness
#print axioms AlephWords.Illustration.witness
#print axioms AlephWords.Illustration.buildRepair
#print axioms AlephWords.Illustration.removeRepair
