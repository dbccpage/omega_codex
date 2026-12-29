import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
`Aleph.«0.8.0.0.0.BilateralRecordChecker»` defines party sheets, an involutive flip, collision
preservation under that flip, and a checker over supplied `KernelRecord` fields.

`checkStep` and `checkCosmosDerivation` read stored fields: `authority`,
`scopeOk`, `uniqueFibersCheck`, `collisionResolved`, `poolLen`, `ledgerLen`,
and `cocycleSum`. Passing those checks is a fact about the stored fields.
The flags are not bound here to a report, a demand, a witness, or a repair.

AuthorityEffect: None.

Results about the flip hold on the two readouts and the need map.
The checker results hold on the stored record fields.

DAG section: aleph:sec_19.

This file restates aleph_001.lean lines 11390-11585.
-/

namespace Aleph.BilateralRecordChecker

/-- `Aleph.Obstruction.O` under the collision name. -/
abbrev Collision {H R A : Type} (report : H → R) (need : H → A) (a b : H) : Prop :=
  Aleph.Obstruction.O report need a b

/-- Readout columns for the two parties. -/
structure PartySheet (H : Type) where
  leftReadout : H → List Bool
  rightReadout : H → List Bool

/-- Swap the two party columns. -/
def PartySheet.flip {H : Type} (s : PartySheet H) : PartySheet H :=
  ⟨s.rightReadout, s.leftReadout⟩

theorem flip_involutive {H : Type} (s : PartySheet H) : s.flip.flip = s := rfl

/-- Sheet together with the need map handed across the parties. -/
structure BilateralTerms (H A : Type) where
  sheet : PartySheet H
  need : H → A

/-- Flip the sheet and keep the need map. -/
def BilateralTerms.flip {H A : Type} (bt : BilateralTerms H A) : BilateralTerms H A :=
  ⟨bt.sheet.flip, bt.need⟩

theorem bilateral_flip_preserves_collision {H A : Type}
    (bt : BilateralTerms H A) (a b : H) :
    Collision bt.flip.sheet.leftReadout bt.flip.need a b ↔
      Collision bt.sheet.rightReadout bt.need a b :=
  Iff.rfl

/-- Six strata: mark, license, separate, lift, glue, authority refusal. -/
inductive Stratum where
  | mark
  | license
  | separate
  | lift
  | glue
  | authorityRefusal
  deriving DecidableEq, Repr

/-- Effect on a kernel record. A checked record carries `none`. -/
inductive AuthorityEffect where
  | none
  | claimed
  deriving DecidableEq, Repr

def authorityIsNone : AuthorityEffect → Bool
  | .none => true
  | .claimed => false

structure KernelRecord where
  stratum : Stratum
  scopeOk : Bool
  uniqueFibersCheck : Bool
  collisionResolved : Bool
  poolLen : Nat
  ledgerLen : Nat
  cocycleSum : Int
  authority : AuthorityEffect
  deriving DecidableEq, Repr

def stratumStep (st : KernelRecord) : Bool :=
  match st.stratum with
  | .mark => st.scopeOk
  | .license => st.scopeOk && st.uniqueFibersCheck
  | .separate => st.collisionResolved
  | .lift => decide (st.ledgerLen <= st.poolLen)
  | .glue => decide (st.cocycleSum = 0)
  | .authorityRefusal => true

def checkStep (st : KernelRecord) : Bool :=
  authorityIsNone st.authority && stratumStep st

def checkCosmosDerivation : List KernelRecord → Bool
  | [] => true
  | step :: rest => checkStep step && checkCosmosDerivation rest

theorem checkCosmosDerivation_sound :
    (steps : List KernelRecord) →
      checkCosmosDerivation steps = true →
        ∀ st ∈ steps, checkStep st = true
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | _step :: rest, h, st, hmem =>
    match Bool.and_eq_true_iff.mp h, List.mem_cons.mp hmem with
    | ⟨hstep, _⟩, Or.inl heq => heq.symm ▸ hstep
    | ⟨_, hrest⟩, Or.inr htail =>
      checkCosmosDerivation_sound rest hrest st htail

theorem cosmos_authority_none (steps : List KernelRecord)
    (h : checkCosmosDerivation steps = true) :
    ∀ st ∈ steps, st.authority = AuthorityEffect.none := by
  intro st hmem
  have hstep : checkStep st = true :=
    checkCosmosDerivation_sound steps h st hmem
  have hauth : authorityIsNone st.authority = true :=
    (Bool.and_eq_true_iff.mp hstep).1
  cases hauthSt : st.authority with
  | none => rfl
  | claimed =>
    rw [hauthSt] at hauth
    exact absurd hauth Bool.false_ne_true

/-- Kernel record whose authority field is `none`. -/
def bareKernel (stratum : Stratum) : KernelRecord where
  stratum := stratum
  scopeOk := true
  uniqueFibersCheck := true
  collisionResolved := true
  poolLen := 0
  ledgerLen := 0
  cocycleSum := 0
  authority := .none

end Aleph.BilateralRecordChecker
