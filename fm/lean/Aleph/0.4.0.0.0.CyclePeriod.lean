/-!
`Aleph.«0.4.0.0.0.CyclePeriod»` defines a three-edge cycle, the edge difference `d0`,
the loop sum `period`, and a gluing certificate whose authority field is none.

`period` adds the three edge values. This file does not state an H¹ class.
`nonzero_period_not_exact` says `twistedOneCochain` has nonzero period and is
not exact. `exact_iff_period_zero` says `IsExact g ↔ period g = 0` for these maps.

AuthorityEffect: None.

Results hold on the terms of the oriented edges, the maps `d0` and `period`,
cochain equality, and the certificate field `authority`.

DAG section: aleph:sec_18.

This file restates aleph_001.lean lines 11271-11389, with the loop-sum name
in place of `d1`.
-/

namespace Aleph.CyclePeriod

/-- Source vertex of directed edge `e` on the cycle `0 → 1 → 2 → 0`. -/
def src (e : Fin 3) : Fin 3 := e

/-- Target vertex of directed edge `e` on the cycle `0 → 1 → 2 → 0`. -/
def tgt : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

abbrev C0 := Fin 3 → Int
abbrev C1 := Fin 3 → Int

def d0 (f : C0) : C1 := fun e => f (tgt e) - f (src e)

/-- Loop sum of the three edge values. -/
def period (g : C1) : Int :=
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩

def IsExact (g : C1) : Prop := ∃ f : C0, d0 f = g

theorem period_comp_d0_zero (f : C0) : period (d0 f) = 0 := by
  dsimp [period, d0, src, tgt]
  omega

/-- For these maps, exact cochains are those whose loop sum is zero. -/
theorem exact_iff_period_zero (g : C1) : IsExact g ↔ period g = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact period_comp_d0_zero f
  · intro h
    let f : C0 := fun v =>
      match v with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => g ⟨0, by decide⟩
      | ⟨2, _⟩ => g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    refine ⟨f, funext fun e => ?_⟩
    match e with
    | ⟨0, _⟩ => dsimp [d0, src, tgt, f]; omega
    | ⟨1, _⟩ => dsimp [d0, src, tgt, f]; omega
    | ⟨2, _⟩ => dsimp [d0, src, tgt, f]; dsimp [period] at h; omega

/-- Edge `0` carries `1`; the other two edges carry `0`. -/
def twistedOneCochain : C1 := fun e => if e.val = 0 then 1 else 0

theorem nonzero_period_not_exact :
    period twistedOneCochain ≠ 0 ∧ ¬ IsExact twistedOneCochain := by
  have hne : period twistedOneCochain ≠ 0 := by decide
  refine ⟨hne, ?_⟩
  intro hex
  rcases hex with ⟨f, hf⟩
  have hzero : period twistedOneCochain = 0 := by
    rw [← hf]
    exact period_comp_d0_zero f
  exact hne hzero

theorem twisted_period_is_one :
    period twistedOneCochain = 1 ∧ ¬ IsExact twistedOneCochain := by
  exact ⟨by decide, nonzero_period_not_exact.2⟩

inductive AuthorityEffect where
  | none
  | claimed
  deriving DecidableEq, Repr

structure GluingReceipt where
  localGreen : Bool
  globalBoundary : Int
  globallyGreen : Bool
  authority : AuthorityEffect
  deriving DecidableEq, Repr

def certifyGluing (g : C1) : GluingReceipt where
  localGreen := true
  globalBoundary := period g
  globallyGreen := decide (period g = 0)
  authority := AuthorityEffect.none

theorem certifyGluing_authority_none (g : C1) :
    (certifyGluing g).authority = AuthorityEffect.none := rfl

/-- The computed global verdict recognizes precisely the exact integer cochains on this cycle. -/
theorem globallyGreen_iff_exact (g : C1) :
    (certifyGluing g).globallyGreen = true ↔ IsExact g := by
  simpa only [certifyGluing, decide_eq_true_eq] using (exact_iff_period_zero g).symm

#print axioms period_comp_d0_zero
#print axioms exact_iff_period_zero
#print axioms globallyGreen_iff_exact
#print axioms nonzero_period_not_exact

end Aleph.CyclePeriod
