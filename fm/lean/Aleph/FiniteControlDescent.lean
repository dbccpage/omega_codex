import Aleph.SemanticQuotient
import Aleph.TwoShipMemory
import Aleph.«0.4.0.0.0.CyclePeriod»
import Aleph.«1.2.0.0.46.SummarySufficiency»

/-!
# Finite-control distinction preservation

A report supports every declared readout after every finite word of total
controls exactly when its kernel is contained in contextual observational
equivalence. Only realized reports need decoder values; no section, surjectivity
onto an invented codomain, finite cardinality or global observer is assumed.

The optional one-step stability test is sufficient, not necessary: preserving
the requested readouts can be weaker than preserving the report itself.
The Q8 and signed-Hadamard fixtures are exact finite countermodels.
No physical equation or choice of controls is derived here.
-/

namespace Aleph.FiniteControlDescent

open Aleph.IR

/-- The represented part of the report codomain, with its existence receipt. -/
def RealizedReport {S R : Type} (q : S → R) : Type :=
  {r : R // ∃ s : S, q s = r}

/-- Each declared demand after each finite control word decodes from the report. -/
def CanDecodeAll {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) : Prop :=
  ∀ (i : D.idx) (w : List Op),
    ∃ decode : RealizedReport q → D.out i,
      ∀ s : S,
        decode ⟨q s, ⟨s, rfl⟩⟩ = D.obs i (evalWord act w s)

/-- Exact criterion, on realized reports, for preserving every demanded distinction
under arbitrary finite sequences of the declared controls. -/
theorem canDecodeAll_iff_sound {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) :
    CanDecodeAll act D q ↔ Sound act D q := by
  constructor
  · intro h s t hst i w
    obtain ⟨decode, hdecode⟩ := h i w
    have himage : (⟨q s, ⟨s, rfl⟩⟩ : RealizedReport q) =
        ⟨q t, ⟨t, rfl⟩⟩ := Subtype.ext hst
    calc
      D.obs i (evalWord act w s) =
          decode (⟨q s, ⟨s, rfl⟩⟩ : RealizedReport q) := (hdecode s).symm
      _ = decode (⟨q t, ⟨t, rfl⟩⟩ : RealizedReport q) := congrArg decode himage
      _ = D.obs i (evalWord act w t) := hdecode t
  · intro h i w
    classical
    refine ⟨(fun z : RealizedReport q =>
      D.obs i (evalWord act w (Classical.choose z.property))), ?_⟩
    intro s
    have hrep :
        q (Classical.choose (show ∃ t : S, q t = q s from ⟨s, rfl⟩)) = q s :=
      Classical.choose_spec (show ∃ t : S, q t = q s from ⟨s, rfl⟩)
    exact h _ s hrep i w

/-- The report kernel survives each individual generator. -/
def KernelStable {S Op R : Type}
    (act : Op → S → S) (q : S → R) : Prop :=
  ∀ (k : Op) (s t : S), q s = q t → q (act k s) = q (act k t)

theorem kernelStable_all_words {S Op R : Type}
    (act : Op → S → S) (q : S → R)
    (h : KernelStable act q) (w : List Op) (s t : S)
    (same : q s = q t) :
    q (evalWord act w s) = q (evalWord act w t) := by
  induction w generalizing s t with
  | nil => exact same
  | cons k ks ih =>
      exact ih (act k s) (act k t) (h k s t same)

/-- Sufficient criterion: stable report fibers and instantaneous readout descent.
It is not claimed necessary without a report-separating demand. -/
theorem kernelStable_and_readout_constant_sound {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R)
    (hstable : KernelStable act q)
    (hread : ∀ i s t, q s = q t → D.obs i s = D.obs i t) :
    Sound act D q := by
  intro s t same i w
  exact hread i _ _ (kernelStable_all_words act q hstable w s t same)

/-- A fixed-partner identity-control quaternion demand sees the sign erased by
the four-value rotation report. All-partner eight-message bounds remain separate. -/
def q8Demand : Demand Aleph.TwoShipMemory.Q8.History where
  idx := Unit
  out := fun _ => Int
  obs := fun _ a => Aleph.TwoShipMemory.Q8.contrast a 0 0

theorem q8_rotation_unsound :
    ¬ Sound (fun (_ : Unit) (a : Aleph.TwoShipMemory.Q8.History) => a)
      q8Demand Aleph.TwoShipMemory.Q8.rotation := by
  intro h
  have heq := h (0 : Aleph.TwoShipMemory.Q8.History) 4
    Aleph.TwoShipMemory.Q8.sign_loss.1 () []
  have contradiction :
      Aleph.TwoShipMemory.Q8.contrast 0 0 0 =
        Aleph.TwoShipMemory.Q8.contrast 4 0 0 := by
    simpa [q8Demand, evalWord] using heq
  exact (by decide :
    Aleph.TwoShipMemory.Q8.contrast 0 0 0 ≠
      Aleph.TwoShipMemory.Q8.contrast 4 0 0) contradiction

open OmegaCodex.Reasoning.SummarySufficiency

/-- Signed two-sector input, with an energy readout after a supplied H₂ gate. -/
def gateDemand : Demand State2 where
  idx := Unit
  out := fun _ => Int
  obs := fun _ st => firstSectorEnergy st

def gateAction (_ : Unit) (st : State2) : State2 := h2Step st

/-- Equal input magnitudes can split under a composed sign-sensitive gate.
This refutes sufficiency of magnitude-only memory, not the gate's admissibility. -/
theorem gate_magnitude_unsound :
    ¬ Sound gateAction gateDemand magSummary := by
  intro h
  let a : State2 := ((1, 0), (1, 0))
  let b : State2 := ((1, 0), (-1, 0))
  have same : magSummary a = magSummary b := by decide
  have heq := h a b same () [()]
  have henergy : firstSectorEnergy (h2Step a) =
      firstSectorEnergy (h2Step b) := by
    simpa [gateDemand, gateAction, evalWord] using heq
  exact (by decide :
    firstSectorEnergy (h2Step a) ≠ firstSectorEnergy (h2Step b)) henergy


/-- Losing the loop period makes a constant report inadequate even with no
nontrivial controls. This is a finite additive-cycle test, not a Regge metric. -/
def cycleDemand : Demand Aleph.CyclePeriod.C1 where
  idx := Unit
  out := fun _ => Int
  obs := fun _ g => Aleph.CyclePeriod.period g

theorem cycle_period_loss_unsound :
    ¬ Sound (fun (_ : Unit) (g : Aleph.CyclePeriod.C1) => g)
      cycleDemand (fun _ => ()) := by
  intro h
  let zeroCycle : Aleph.CyclePeriod.C1 := fun _ => 0
  have heq := h zeroCycle Aleph.CyclePeriod.twistedOneCochain rfl () []
  have hperiod : Aleph.CyclePeriod.period zeroCycle =
      Aleph.CyclePeriod.period Aleph.CyclePeriod.twistedOneCochain := by
    simpa [cycleDemand, evalWord] using heq
  have hzero : Aleph.CyclePeriod.period zeroCycle = 0 := by decide
  have hone := Aleph.CyclePeriod.twisted_period_is_one.1
  rw [hzero, hone] at hperiod
  exact (by decide : (0 : Int) ≠ 1) hperiod

#print axioms canDecodeAll_iff_sound
#print axioms kernelStable_all_words
#print axioms kernelStable_and_readout_constant_sound
#print axioms q8_rotation_unsound
#print axioms gate_magnitude_unsound
#print axioms cycle_period_loss_unsound


/-- Bounded contextual equivalence, using the canonical word evaluator. -/
def EqUpTo {S Op : Type} (act : Op → S → S) (D : Demand S)
    (n : Nat) (x y : S) : Prop :=
  ∀ i w, w.length ≤ n → D.obs i (evalWord act w x) = D.obs i (evalWord act w y)

theorem eqUpTo_succ_iff {S Op : Type} (act : Op → S → S) (D : Demand S)
    (n : Nat) (x y : S) :
    EqUpTo act D (n+1) x y ↔
      EqUpTo act D n x y ∧ ∀ c, EqUpTo act D n (act c x) (act c y) := by
  constructor
  · intro h
    refine ⟨fun i w hw => h i w (Nat.le_trans hw (Nat.le_succ n)), ?_⟩
    intro c i w hw
    exact h i (c :: w) (Nat.succ_le_succ hw)
  · intro ⟨h, hs⟩ i w hw
    cases w with
    | nil => exact h i [] (Nat.zero_le n)
    | cons c ws => exact hs c i ws (Nat.le_of_succ_le_succ hw)

theorem eqUpTo_stable {S Op : Type} (act : Op → S → S) (D : Demand S)
    (n : Nat)
    (stable : ∀ x y, EqUpTo act D n x y → EqUpTo act D (n+1) x y)
    (x y : S) : EqUpTo act D n x y ↔ equivD act D x y := by
  constructor
  · intro h
    apply equivD_maximal act D (EqUpTo act D n) _ _ h
    · intro c a b hab
      exact ((eqUpTo_succ_iff act D n a b).mp (stable a b hab)).2 c
    · intro i a b hab
      exact hab i [] (Nat.zero_le n)
  · intro h i w _
    exact h i w

/-- Least adequate refinement retaining the original report distinctions.
This is a relation-level construction, not a finite search algorithm. -/
def liftKernel {S Op R : Type} (act : Op → S → S) (D : Demand S)
    (q : S → R) (x y : S) : Prop :=
  q x = q y ∧ equivD act D x y

theorem liftKernel_equivalence {S Op R : Type} (act : Op → S → S)
    (D : Demand S) (q : S → R) : Equivalence (liftKernel act D q) where
  refl x := ⟨rfl, equivD_refl act D x⟩
  symm h := ⟨h.1.symm, equivD_symm act D h.2⟩
  trans h k := ⟨h.1.trans k.1, equivD_trans act D h.2 k.2⟩

theorem liftKernel_maximal {S Op R : Type} (act : Op → S → S)
    (D : Demand S) (q : S → R) (K : S → S → Prop)
    (preserve : ∀ x y, K x y → q x = q y)
    (adequate : ∀ x y, K x y → equivD act D x y)
    (x y : S) (h : K x y) : liftKernel act D q x y :=
  ⟨preserve x y h, adequate x y h⟩

theorem liftKernel_unchanged_iff {S Op R : Type} (act : Op → S → S)
    (D : Demand S) (q : S → R) :
    (∀ x y, q x = q y ↔ liftKernel act D q x y) ↔ Sound act D q := by
  constructor
  · intro h x y hq
    exact ((h x y).mp hq).2
  · intro h x y
    exact ⟨fun hq => ⟨hq, h x y hq⟩, fun hk => hk.1⟩

#print axioms eqUpTo_succ_iff
#print axioms eqUpTo_stable
#print axioms liftKernel_equivalence
#print axioms liftKernel_maximal
#print axioms liftKernel_unchanged_iff

end Aleph.FiniteControlDescent
