import Aleph.«0.4.0.0.0.CyclePeriod»

/-!
# Boolean edge gluing on the oriented three-cycle

Satisfying each edge separately allows independent endpoint choices. The twisted
example prevents a single vertex labeling from satisfying the three edges together.
-/

namespace Aleph.CycleChecks

open Aleph.CyclePeriod (src tgt C1 IsExact period twistedOneCochain certifyGluing)

theorem d1_zero_iff_exact (g : C1) : period g = 0 ↔ IsExact g :=
  (CyclePeriod.exact_iff_period_zero g).symm

def edgeMatches (g : Fin 3 → Bool) (f : Fin 3 → Bool) (e : Fin 3) : Bool :=
  (xor (f (src e)) (f (tgt e))) == g e

def LocallyGreen (g : Fin 3 → Bool) : Prop :=
  ∀ e : Fin 3, ∃ a b : Bool, (xor a b) == g e

def GloballyGreen (g : Fin 3 → Bool) : Prop :=
  ∃ f : Fin 3 → Bool, ∀ e : Fin 3, edgeMatches g f e = true

def twistCycle : Fin 3 → Bool := fun e => decide (e.val = 0)

theorem twistCycle_locally_green_globally_red :
    LocallyGreen twistCycle ∧ ¬ GloballyGreen twistCycle := by
  refine ⟨?_, ?_⟩
  · intro e
    match e with
    | ⟨0, _⟩ => exact ⟨false, true, rfl⟩
    | ⟨1, _⟩ => exact ⟨false, false, rfl⟩
    | ⟨2, _⟩ => exact ⟨false, false, rfl⟩
  · rintro ⟨f, hf⟩
    have h0 : edgeMatches twistCycle f ⟨0, by decide⟩ = true := hf ⟨0, by decide⟩
    have h1 : edgeMatches twistCycle f ⟨1, by decide⟩ = true := hf ⟨1, by decide⟩
    have h2 : edgeMatches twistCycle f ⟨2, by decide⟩ = true := hf ⟨2, by decide⟩
    have hnone : ∀ (b0 b1 b2 : Bool),
        ¬ ((xor b0 b1 == true) ∧ (xor b1 b2 == false) ∧ (xor b2 b0 == false)) := by
      decide
    exact hnone (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩)
      ⟨h0, h1, h2⟩

theorem twistedOneCochain_receipt_check :
    certifyGluing twistedOneCochain =
      { localGreen := true, globalBoundary := 1, globallyGreen := false, authority := .none } := by
  decide

#print axioms twistCycle_locally_green_globally_red
#print axioms twistedOneCochain_receipt_check

end Aleph.CycleChecks
