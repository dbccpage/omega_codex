import Aleph.SemanticQuotient
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.0.0.0.0.MinusOne»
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
  have same : magSummary a = magSummary b := by dsimp only [a, b]; decide
  have heq := h a b same () [()]
  have henergy : firstSectorEnergy (h2Step a) =
      firstSectorEnergy (h2Step b) := by
    simpa [gateDemand, gateAction, evalWord] using heq
  exact (by dsimp only [a, b]; decide :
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
  have hzero : Aleph.CyclePeriod.period zeroCycle = 0 := by dsimp only [zeroCycle]; decide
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


theorem eqUpTo_equivalence {S Op : Type} (act : Op → S → S)
    (D : Demand S) (n : Nat) : Equivalence (EqUpTo act D n) where
  refl _ _ _ _ := rfl
  symm h i w hw := (h i w hw).symm
  trans h k i w hw := (h i w hw).trans (k i w hw)

theorem liftKernel_no_obstruction {S Op R : Type} (act : Op → S → S)
    (D : Demand S) (q : S → R) (x y : S) :
    ¬ (liftKernel act D q x y ∧ ¬ equivD act D x y) :=
  fun h => h.2 h.1.2

theorem liftKernel_witness_iff {S Op R : Type} (act : Op → S → S)
    (D : Demand S) (q : S → R) (x y : S) :
    (q x = q y ∧ ¬ liftKernel act D q x y) ↔
      (q x = q y ∧ ¬ equivD act D x y) :=
  ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩,
   fun h => ⟨h.1, fun e => h.2 e.2⟩⟩

theorem liftKernel_idempotent {S Op R : Type} (act : Op → S → S)
    (D : Demand S) (q : S → R) (x y : S) :
    (liftKernel act D q x y ∧ equivD act D x y) ↔
      liftKernel act D q x y :=
  ⟨And.left, fun h => ⟨h, h.2⟩⟩

/-- Three-state countermodel: adequacy does not require report stability. -/
def smallStep (_ : Unit) (x : Fin 3) : Fin 3 :=
  if x.val = 0 then 0 else 2

def smallReport (x : Fin 3) : Nat := if x.val = 2 then 1 else 0

def smallDemand : Demand (Fin 3) where
  idx := Unit
  out := fun _ => Bool
  obs := fun _ _ => false

theorem small_sound_not_stable :
    Sound smallStep smallDemand smallReport ∧
      ¬ KernelStable smallStep smallReport := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  exact (by decide : smallReport (smallStep () 0) ≠
    smallReport (smallStep () 1)) (h () 0 1 rfl)

/-- Closed real projective rays, not unnormalized amplitude vectors. -/
inductive Ray4 where
  | r10 | r01 | r11 | r1m
  deriving DecidableEq

def rayVector : Ray4 → Int × Int
  | .r10 => (1,0)
  | .r01 => (0,1)
  | .r11 => (1,1)
  | .r1m => (1,-1)

def rayH : Ray4 → Ray4
  | .r10 => .r11
  | .r01 => .r1m
  | .r11 => .r10
  | .r1m => .r01

def rayX : Ray4 → Ray4
  | .r10 => .r01
  | .r01 => .r10
  | .r11 => .r11
  | .r1m => .r1m

def rayZ : Ray4 → Ray4
  | .r10 => .r10
  | .r01 => .r01
  | .r11 => .r1m
  | .r1m => .r11

def rayRead : Ray4 → Nat
  | .r10 => 2
  | .r01 => 0
  | .r11 => 1
  | .r1m => 1

def rayCross (u v : Int × Int) : Prop := u.1 * v.2 = u.2 * v.1

instance (u v : Int × Int) : Decidable (rayCross u v) :=
  inferInstanceAs (Decidable (u.1 * v.2 = u.2 * v.1))

theorem ray_controls_closed (r : Ray4) :
    rayCross ((rayVector r).1 + (rayVector r).2,
      (rayVector r).1 - (rayVector r).2) (rayVector (rayH r)) ∧
    rayCross ((rayVector r).2, (rayVector r).1) (rayVector (rayX r)) ∧
    rayCross ((rayVector r).1, -(rayVector r).2) (rayVector (rayZ r)) := by
  cases r <;> decide

def rayDemand : Demand Ray4 where
  idx := Unit
  out := fun _ => Nat
  obs := fun _ => rayRead

def rayZX (c : Bool) : Ray4 → Ray4 := if c then rayX else rayZ

theorem rayZX_stable : KernelStable rayZX rayRead := by
  intro c x y h
  cases c <;> cases x <;> cases y <;>
    simp_all [rayZX, rayRead, rayX, rayZ]

theorem rayZX_sound : Sound rayZX rayDemand rayRead :=
  kernelStable_and_readout_constant_sound rayZX rayDemand rayRead
    rayZX_stable (fun _ _ _ h => h)

theorem rayH_unsound :
    ¬ Sound (fun (_ : Unit) => rayH) rayDemand rayRead := by
  intro h
  exact (by decide : rayRead (rayH .r11) ≠ rayRead (rayH .r1m))
    (h .r11 .r1m rfl () [()])

#print axioms eqUpTo_equivalence
#print axioms liftKernel_witness_iff
#print axioms liftKernel_idempotent
#print axioms small_sound_not_stable
#print axioms ray_controls_closed
#print axioms rayZX_sound
#print axioms rayH_unsound


/-- Exact repair invariant: preserve the original adequate pairs, not all E pairs. -/
theorem repair_exact {S : Type} (K E G : S → S → Prop)
    (preserve : ∀ x y, K x y → E x y → G x y)
    (adequate : ∀ x y, K x y → G x y → E x y)
    (x y : S) : (K x y ∧ G x y) ↔ (K x y ∧ E x y) :=
  ⟨fun h => ⟨h.1, adequate x y h.1 h.2⟩,
   fun h => ⟨h.1, preserve x y h.1 h.2⟩⟩

/-- Enumerate candidate words by length. No completeness assumption is hidden. -/
def wordsExact {C : Type} (cs : List C) : Nat → List (List C)
  | 0 => [[]]
  | n+1 => cs.flatMap (fun c => (wordsExact cs n).map (fun w => c :: w))

def wordsBounded {C : Type} (cs : List C) : Nat → List (List C)
  | 0 => [[]]
  | n+1 => wordsBounded cs n ++ wordsExact cs (n+1)

/-- Bounded executable search, ordered by word length. Certification pending. -/
def searchDistinction {S C : Type} (act : C → S → S) (D : Demand S)
    [∀ i : D.idx, DecidableEq (D.out i)]
    (cs : List C) (is : List D.idx) (n : Nat) (x y : S) :
    Option (List C × D.idx) :=
  ((wordsBounded cs n).flatMap (fun w => is.map (fun i => (w,i)))).find?
    (fun p => decide (D.obs p.2 (evalWord act p.1 x) ≠
      D.obs p.2 (evalWord act p.1 y)))

/-- Sandwich fixture reuses the existing three-state transition. -/
def sandwichDemand : Demand (Fin 3) where
  idx := Unit
  out := fun _ => Nat
  obs := fun _ => smallReport

instance : ∀ i : sandwichDemand.idx, DecidableEq (sandwichDemand.out i) :=
  fun _ => inferInstanceAs (DecidableEq Nat)

theorem sandwich_obstruction : ¬ Sound smallStep sandwichDemand smallReport := by
  intro h
  exact (by decide : smallReport (smallStep () 0) ≠ smallReport (smallStep () 1))
    (h 0 1 rfl () [()])

#print axioms repair_exact
#print axioms sandwich_obstruction


/-- Membership in an exact-length enumeration certifies length and alphabet. -/
theorem wordsExact_valid {C : Type} (cs : List C) (k : Nat)
    (w : List C) (h : w ∈ wordsExact cs k) :
    w.length = k ∧ ∀ c ∈ w, c ∈ cs := by
  induction k generalizing w with
  | zero =>
    simp [wordsExact] at h
    subst w
    simp
  | succ k ih =>
    simp only [wordsExact, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, v, hv, rfl⟩ := h
    obtain ⟨hl, ha⟩ := ih v hv
    refine ⟨congrArg Nat.succ hl, ?_⟩
    intro a hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact hc
    · exact ha a ht

theorem wordsBounded_valid {C : Type} (cs : List C) (n : Nat)
    (w : List C) (h : w ∈ wordsBounded cs n) :
    w.length ≤ n ∧ ∀ c ∈ w, c ∈ cs := by
  induction n with
  | zero =>
    obtain ⟨hl, ha⟩ := wordsExact_valid cs 0 w h
    exact ⟨Nat.le_of_eq hl, ha⟩
  | succ n ih =>
    simp only [wordsBounded, List.mem_append] at h
    rcases h with h | h
    · exact ⟨Nat.le_trans (ih h).1 (Nat.le_succ n), (ih h).2⟩
    · obtain ⟨hl, ha⟩ := wordsExact_valid cs (n+1) w h
      exact ⟨Nat.le_of_eq hl, ha⟩

private theorem search_find_valid {A : Type} (p : A → Bool)
    (xs : List A) (a : A) (h : xs.find? p = some a) :
    a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    cases hb : p b with
    | false =>
      have ht : bs.find? p = some a := by simpa [List.find?, hb] using h
      exact ⟨List.mem_cons.mpr (Or.inr (ih ht).1), (ih ht).2⟩
    | true =>
      have he : b = a := by simpa [List.find?, hb] using h
      subst a
      exact ⟨List.mem_cons.mpr (Or.inl rfl), hb⟩

theorem searchDistinction_sound {S C : Type}
    (act : C → S → S) (D : Demand S)
    [∀ i : D.idx, DecidableEq (D.out i)]
    (cs : List C) (is : List D.idx)
    (n : Nat) (x y : S) (w : List C) (i : D.idx)
    (h : searchDistinction act D cs is n x y = some (w,i)) :
    w.length ≤ n ∧ (∀ c ∈ w, c ∈ cs) ∧ i ∈ is ∧
      D.obs i (evalWord act w x) ≠ D.obs i (evalWord act w y) := by
  unfold searchDistinction at h
  obtain ⟨hm, hp⟩ := search_find_valid _ _ _ h
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨v, hv, j, hj, he, hi⟩ := hm
  subst v
  subst j
  obtain ⟨hl, ha⟩ := wordsBounded_valid cs n w hv
  exact ⟨hl, ha, hj, of_decide_eq_true hp⟩

theorem sandwich_bound_zero :
    searchDistinction smallStep sandwichDemand [()] [()] 0 0 1 = none := by decide

theorem sandwich_bound_one :
    searchDistinction smallStep sandwichDemand [()] [()] 1 0 1 =
      some ([()], ()) := rfl

#print axioms wordsExact_valid
#print axioms wordsBounded_valid
#print axioms searchDistinction_sound
#print axioms sandwich_bound_zero
#print axioms sandwich_bound_one


/-- Every word over the supplied alphabet occurs in its exact-length block. -/
theorem mem_wordsExact {C : Type} (cs : List C) (w : List C)
    (hw : ∀ c ∈ w, c ∈ cs) : w ∈ wordsExact cs w.length := by
  induction w with
  | nil => simp [wordsExact]
  | cons c ws ih =>
    have hc : c ∈ cs := hw c (List.mem_cons.mpr (Or.inl rfl))
    have ht : ws ∈ wordsExact cs ws.length :=
      ih (fun a ha => hw a (List.mem_cons.mpr (Or.inr ha)))
    simp only [List.length_cons, wordsExact, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, ws, ht, rfl⟩

theorem mem_wordsBounded_of_wordsExact {C : Type} (cs : List C)
    (n k : Nat) (hk : k ≤ n) (w : List C)
    (hw : w ∈ wordsExact cs k) : w ∈ wordsBounded cs n := by
  induction n with
  | zero =>
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact hw
  | succ n ih =>
    simp only [wordsBounded, List.mem_append]
    if h : k ≤ n then
      exact Or.inl (ih h)
    else
      have he : k = n + 1 := by omega
      subst k
      exact Or.inr hw

private theorem search_find_exists {A : Type} (p : A → Bool)
    (xs : List A) (a : A) (ha : a ∈ xs) (hp : p a = true) :
    ∃ b, xs.find? p = some b := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    cases hb : p b with
    | true => exact ⟨b, by simp [List.find?, hb]⟩
    | false =>
      rcases List.mem_cons.mp ha with he | ht
      · subst a
        simp [hb] at hp
      · obtain ⟨z, hz⟩ := ih ht
        exact ⟨z, by simpa [List.find?, hb] using hz⟩

/-- Completeness is relative to the supplied finite lists, not the ambient types. -/
theorem searchDistinction_complete {S C : Type}
    (act : C → S → S) (D : Demand S)
    [∀ i : D.idx, DecidableEq (D.out i)]
    (cs : List C) (is : List D.idx)
    (n : Nat) (x y : S) (w : List C) (i : D.idx)
    (hlen : w.length ≤ n) (hw : ∀ c ∈ w, c ∈ cs)
    (hi : i ∈ is)
    (hdiff : D.obs i (evalWord act w x) ≠ D.obs i (evalWord act w y)) :
    ∃ w' i', searchDistinction act D cs is n x y = some (w', i') := by
  have hb := mem_wordsBounded_of_wordsExact cs n w.length hlen w
    (mem_wordsExact cs w hw)
  let candidates := (wordsBounded cs n).flatMap (fun v => is.map (fun j => (v,j)))
  let p : List C × D.idx → Bool := fun z =>
    decide (D.obs z.2 (evalWord act z.1 x) ≠ D.obs z.2 (evalWord act z.1 y))
  have hm : (w,i) ∈ candidates := by
    simp only [candidates, List.mem_flatMap, List.mem_map]
    exact ⟨w, hb, i, hi, rfl⟩
  have hp : p (w,i) = true := decide_eq_true hdiff
  obtain ⟨⟨v,j⟩, hf⟩ := search_find_exists p candidates (w,i) hm hp
  exact ⟨v,j,hf⟩

theorem search_empty_controls :
    searchDistinction smallStep sandwichDemand [] [()] 2 0 2 =
      some ([], ()) := rfl

theorem search_empty_demands :
    searchDistinction smallStep sandwichDemand [()] [] 2 0 1 = none := by decide

theorem search_duplicate_entries :
    searchDistinction smallStep sandwichDemand [(),()] [(),()] 1 0 1 =
      some ([()], ()) := rfl

#print axioms mem_wordsExact
#print axioms mem_wordsBounded_of_wordsExact
#print axioms searchDistinction_complete
#print axioms search_empty_controls
#print axioms search_empty_demands
#print axioms search_duplicate_entries


private theorem search_find_append_left {A : Type} (p : A → Bool)
    (xs ys : List A) (a : A) (ha : a ∈ xs) (hp : p a = true) :
    (xs ++ ys).find? p = xs.find? p := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    cases hb : p b with
    | true => simp [List.find?, hb]
    | false =>
      rcases List.mem_cons.mp ha with rfl | ht
      · simp [hb] at hp
      · simpa [List.find?, hb] using ih ht

private theorem wordsBounded_prefix {C : Type} (cs : List C)
    (k n : Nat) (hkn : k ≤ n) :
    ∃ rest : List (List C), wordsBounded cs n = wordsBounded cs k ++ rest := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst k
    exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    if h : k ≤ n then
      obtain ⟨rest, hrest⟩ := ih h
      refine ⟨rest ++ wordsExact cs (n + 1), ?_⟩
      change wordsBounded cs n ++ wordsExact cs (n + 1) = _
      rw [hrest, List.append_assoc]
    else
      have he : k = n + 1 := by omega
      subst k
      exact ⟨[], (List.append_nil _).symm⟩

/-- Shortest witness relative to the supplied control and demand lists. -/
theorem searchDistinction_minimal {S C : Type}
    (act : C → S → S) (D : Demand S)
    [∀ i : D.idx, DecidableEq (D.out i)]
    (cs : List C) (is : List D.idx)
    (n : Nat) (x y : S) (wf : List C) (jf : D.idx)
    (hf : searchDistinction act D cs is n x y = some (wf, jf))
    (w : List C) (i : D.idx)
    (hw : ∀ c ∈ w, c ∈ cs) (hi : i ∈ is)
    (hdiff : D.obs i (evalWord act w x) ≠ D.obs i (evalWord act w y)) :
    wf.length ≤ w.length := by
  if hwn : w.length ≤ n then
    obtain ⟨rest, hpref⟩ := wordsBounded_prefix cs w.length n hwn
    let f : List C → List (List C × D.idx) := fun v => is.map (fun j => (v,j))
    let p : List C × D.idx → Bool := fun z =>
      decide (D.obs z.2 (evalWord act z.1 x) ≠ D.obs z.2 (evalWord act z.1 y))
    have hb := mem_wordsBounded_of_wordsExact cs w.length w.length
      (Nat.le_refl _) w (mem_wordsExact cs w hw)
    have hm : (w,i) ∈ (wordsBounded cs w.length).flatMap f := by
      simp only [f, List.mem_flatMap, List.mem_map]
      exact ⟨w, hb, i, hi, rfl⟩
    have hp : p (w,i) = true := decide_eq_true hdiff
    have he : searchDistinction act D cs is n x y =
        searchDistinction act D cs is w.length x y := by
      change ((wordsBounded cs n).flatMap f).find? p =
        ((wordsBounded cs w.length).flatMap f).find? p
      rw [hpref, List.flatMap_append]
      exact search_find_append_left p _ _ (w,i) hm hp
    exact (searchDistinction_sound act D cs is w.length x y wf jf
      (he.symm.trans hf)).1
  else
    have hl := (searchDistinction_sound act D cs is n x y wf jf hf).1
    omega

private def minStep (c : Bool) (x : Fin 3) : Fin 3 :=
  if c then smallStep () x else x

theorem searchDistinction_minimal_fixture :
    searchDistinction minStep sandwichDemand [false, true] [()] 2 0 1 =
      some ([true], ()) := rfl

#print axioms searchDistinction_minimal
#print axioms searchDistinction_minimal_fixture

/-- Reconcile the two existing obstruction predicates without changing their owners. -/
theorem kernelO_iff_obstructionO {X R Q : Type}
    (q : X → R) (need : X → Q) (a b : X) :
    Aleph.MinusOne.KernelO q need a b ↔ Aleph.Obstruction.O q need a b :=
  Iff.rfl

/-- Specialize the existing realized-fiber descent theorem to contextual readouts. -/
theorem canDecodeAllFiber_iff_sound {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) :
    (∀ (i : D.idx) (w : List Op),
      ∃ decode : Aleph.Obstruction.RealizedReportFiber q → D.out i,
        ∀ s : S, decode (Quotient.mk (Aleph.Obstruction.ReportKernel q) s) =
          D.obs i (evalWord act w s)) ↔ Sound act D q := by
  constructor
  · intro h a b hab i w
    exact (Aleph.Obstruction.realized_fiber_decode_iff q
      (fun s => D.obs i (evalWord act w s))).mp (h i w) a b hab
  · intro h i w
    exact (Aleph.Obstruction.realized_fiber_decode_iff q
      (fun s => D.obs i (evalWord act w s))).mpr (fun a b hab => h a b hab i w)

/-- Reuse the canonical demand union rather than introduce another union API. -/
def reportDemand {S R : Type} (q : S → R) : Demand S where
  idx := Unit
  out := fun _ => R
  obs := fun _ => q

def stableLiftKernel {S Op R : Type} (act : Op → S → S) (D : Demand S)
    (q : S → R) (x y : S) : Prop :=
  equivD act (D.union (reportDemand q)) x y

theorem stableLiftKernel_refines_liftKernel {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) (x y : S)
    (h : stableLiftKernel act D q x y) : liftKernel act D q x y :=
  ⟨h (Sum.inr ()) [], fun i w => h (Sum.inl i) w⟩

theorem stableLiftKernel_compat {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R)
    (c : Op) (x y : S) (h : stableLiftKernel act D q x y) :
    stableLiftKernel act D q (act c x) (act c y) :=
  equivD_congr act (D.union (reportDemand q)) h c

theorem stableLiftKernel_maximal {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) (K : S → S → Prop)
    (hc : ∀ c x y, K x y → K (act c x) (act c y))
    (hq : ∀ x y, K x y → q x = q y)
    (hd : ∀ i x y, K x y → D.obs i x = D.obs i y)
    {x y : S} (h : K x y) : stableLiftKernel act D q x y := by
  apply equivD_maximal act (D.union (reportDemand q)) K hc _ h
  intro i a b hab
  cases i with
  | inl j => exact hd j a b hab
  | inr j => exact hq a b hab

theorem stableLiftKernel_strict_on_smallStep :
    liftKernel smallStep smallDemand smallReport 0 1 ∧
      ¬ stableLiftKernel smallStep smallDemand smallReport 0 1 := by
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_⟩
  intro h
  exact (by decide : smallReport (smallStep () 0) ≠ smallReport (smallStep () 1))
    (h (Sum.inr ()) [()])

theorem searchDistinction_none_iff_eqUpTo {S C : Type}
    (act : C → S → S) (D : Demand S)
    [∀ i : D.idx, DecidableEq (D.out i)]
    (cs : List C) (is : List D.idx)
    (hcs : ∀ c : C, c ∈ cs) (his : ∀ i : D.idx, i ∈ is)
    (n : Nat) (x y : S) :
    searchDistinction act D cs is n x y = none ↔ EqUpTo act D n x y := by
  constructor
  · intro hnone i w hw
    if h : D.obs i (evalWord act w x) = D.obs i (evalWord act w y) then
      exact h
    else
      obtain ⟨v, j, hf⟩ := searchDistinction_complete act D cs is n x y w i
        hw (fun c _ => hcs c) (his i) h
      rw [hnone] at hf
      cases hf
  · intro heq
    cases hres : searchDistinction act D cs is n x y with
    | none => rfl
    | some p =>
      obtain ⟨hlen, _, _, hdiff⟩ :=
        searchDistinction_sound act D cs is n x y p.1 p.2 hres
      exact False.elim (hdiff (heq p.2 p.1 hlen))

#print axioms kernelO_iff_obstructionO
#print axioms canDecodeAllFiber_iff_sound
#print axioms stableLiftKernel_refines_liftKernel
#print axioms stableLiftKernel_compat
#print axioms stableLiftKernel_maximal
#print axioms stableLiftKernel_strict_on_smallStep
#print axioms searchDistinction_none_iff_eqUpTo

end Aleph.FiniteControlDescent
