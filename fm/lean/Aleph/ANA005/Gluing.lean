/-!
`Aleph.ANA005.Gluing` defines a three-edge cycle, coboundaries `d0` and `d1`,
a non-exact 1-cochain, and a gluing certificate whose authority field is none.

AuthorityEffect: None.

Results hold on the terms of the oriented edges, the maps `d0` and `d1`,
cochain equality, and the certificate field `authority`.

DAG section: aleph:sec_18.

This file restates aleph_001.lean lines 11271-11389.
-/

namespace Aleph.ANA005.Gluing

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

def d1 (g : C1) : Int :=
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩

def IsExact (g : C1) : Prop := ∃ f : C0, d0 f = g

theorem d1_comp_d0_zero (f : C0) : d1 (d0 f) = 0 := by
  dsimp [d1, d0, src, tgt]
  omega

/-- Edge `0` carries `1`; the other two edges carry `0`. -/
def twistedOneCochain : C1 := fun e => if e.val = 0 then 1 else 0

theorem nonExactCocycle_h1_nonzero :
    d1 twistedOneCochain ≠ 0 ∧ ¬ IsExact twistedOneCochain := by
  have hne : d1 twistedOneCochain ≠ 0 := by decide
  refine ⟨hne, ?_⟩
  intro hex
  rcases hex with ⟨f, hf⟩
  have hzero : d1 twistedOneCochain = 0 := by
    rw [← hf]
    exact d1_comp_d0_zero f
  exact hne hzero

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
  globalBoundary := d1 g
  globallyGreen := decide (d1 g = 0)
  authority := AuthorityEffect.none

theorem certifyGluing_authority_none (g : C1) :
    (certifyGluing g).authority = AuthorityEffect.none := rfl

end Aleph.ANA005.Gluing
