import Aleph.«0.4.1.0.0.IntegerCochains»
import Aleph.«0.0.0.0.1.Relation»

/-!
Three reported processes each label corresponding events by an integer. An edge
relates two such labels by addition of a supplied offset. The edge translations
compose, and translating every local origin changes only the coboundary part.
-/

namespace Aleph.RelativeClocks

open CyclePeriod

def correspond (offset : C1) (edge : Fin 3) (localReading : Int) : Int :=
  localReading + offset edge

def circuit (offset : C1) (start : Int) :=
  correspond offset 2 (correspond offset 1 (correspond offset 0 start))

theorem circuit_value (offset : C1) (start : Int) :
    circuit offset start = start + period offset := by
  change ((start + offset 0) + offset 1) + offset 2 = start + ((offset 0 + offset 1) + offset 2)
  omega

def aligned (offset : C1) (origins : C0) : Prop :=
  ∀ i t, correspond offset i (t + origins (src i)) = t + origins (tgt i)

theorem aligned_iff (g : C1) (origin : C0) : aligned g origin ↔ d0 origin = g := by
  constructor
  · intro h
    funext i
    have e := h i 0
    dsimp [correspond] at e
    unfold d0
    omega
  · intro h i t
    have e := congrFun h i
    dsimp [d0] at e
    unfold correspond
    omega

theorem shared_origin_iff (g : C1) :
    (∃ origin, aligned g origin) ↔ (∀ t, circuit g t = t) := by
  constructor
  · rintro ⟨origin,h⟩ t
    have z := (exact_iff_period_zero g).mp ⟨origin, (aligned_iff g origin).mp h⟩
    rw [circuit_value, z, Int.add_zero]
  · intro h
    have h0 := h 0
    rw [circuit_value, Int.zero_add] at h0
    obtain ⟨f,hf⟩ := (exact_iff_period_zero g).mpr h0
    exact ⟨f, (aligned_iff g f).mpr hf⟩

/-- Reset the origin of process i by shift i. -/
def rebase (g : C1) (shift : C0) : C1 := fun e => g e + d0 shift e

theorem translate_edge (g : C1) (shift : C0) (e : Fin 3) (t : Int) :
    correspond (rebase g shift) e (t + shift (src e)) = correspond g e t + shift (tgt e) := by
  unfold correspond rebase d0
  omega

theorem period_rebase (g : C1) (shift : C0) : period (rebase g shift) = period g := by
  have z := period_comp_d0_zero shift
  unfold period rebase at *
  omega

theorem no_common_clock : ¬ ∃ origin, aligned twistedOneCochain origin := by
  rintro ⟨f,h⟩
  exact nonzero_period_not_exact.2 ⟨f,(aligned_iff _ _).mp h⟩

/-- Compare the results of two reported correspondences on their integer codomain. -/
def agreement {X : Type} (reading : X → Int) (a b : X) : Prop :=
  Relation.ofComparison (fun x y : X => reading x - reading y) (fun z : Int => z = 0) a b

theorem agreement_iff {X : Type} (reading : X → Int) (a b : X) :
    agreement reading a b ↔ reading a = reading b := by
  change reading a - reading b = 0 ↔ reading a = reading b
  omega

#print axioms shared_origin_iff
#print axioms period_rebase
#print axioms no_common_clock

end Aleph.RelativeClocks
