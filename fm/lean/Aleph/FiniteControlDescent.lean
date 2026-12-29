import Aleph.SemanticQuotient
import Aleph.«0.0.0.0.4.FiberObstruction»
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

/-- The single-readout demand presenting a report function itself. -/
def reportDemand {S R : Type} (q : S → R) : Demand S where
  idx := Unit
  out := fun _ => R
  obs := fun _ => q

/-- A fixed-partner identity-control quaternion demand sees the sign erased by
the four-value rotation report. All-partner eight-message bounds remain separate. -/
def q8Demand : Demand Aleph.TwoShipMemory.Q8.History :=
  reportDemand (fun a => Aleph.TwoShipMemory.Q8.contrast a 0 0)

theorem q8_rotation_unsound :
    ¬ Sound (fun (_ : Unit) (a : Aleph.TwoShipMemory.Q8.History) => a)
      q8Demand Aleph.TwoShipMemory.Q8.rotation := by
  intro h
  have heq := h (0 : Aleph.TwoShipMemory.Q8.History) 4
    Aleph.TwoShipMemory.Q8.sign_loss.1 () []
  have contradiction :
      Aleph.TwoShipMemory.Q8.contrast 0 0 0 =
        Aleph.TwoShipMemory.Q8.contrast 4 0 0 := by
    simpa [q8Demand, reportDemand, evalWord] using heq
  exact (by decide :
    Aleph.TwoShipMemory.Q8.contrast 0 0 0 ≠
      Aleph.TwoShipMemory.Q8.contrast 4 0 0) contradiction

open OmegaCodex.Reasoning.SummarySufficiency

/-- Signed two-sector input, with an energy readout after a supplied H₂ gate. -/
def gateDemand : Demand State2 := reportDemand firstSectorEnergy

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
    simpa [gateDemand, reportDemand, gateAction, evalWord] using heq
  exact (by dsimp only [a, b]; decide :
    firstSectorEnergy (h2Step a) ≠ firstSectorEnergy (h2Step b)) henergy


/-- Losing the loop period makes a constant report inadequate even with no
nontrivial controls. This is a finite additive-cycle test, not a Regge metric. -/
def cycleDemand : Demand Aleph.CyclePeriod.C1 :=
  reportDemand Aleph.CyclePeriod.period

theorem cycle_period_loss_unsound :
    ¬ Sound (fun (_ : Unit) (g : Aleph.CyclePeriod.C1) => g)
      cycleDemand (fun _ => ()) := by
  intro h
  let zeroCycle : Aleph.CyclePeriod.C1 := fun _ => 0
  have heq := h zeroCycle Aleph.CyclePeriod.twistedOneCochain rfl () []
  have hperiod : Aleph.CyclePeriod.period zeroCycle =
      Aleph.CyclePeriod.period Aleph.CyclePeriod.twistedOneCochain := by
    simpa [cycleDemand, reportDemand, evalWord] using heq
  have hzero : Aleph.CyclePeriod.period zeroCycle = 0 := by dsimp only [zeroCycle]; decide
  have hone := Aleph.CyclePeriod.twisted_period_is_one.1
  rw [hzero, hone] at hperiod
  exact (by decide : (0 : Int) ≠ 1) hperiod



section BoundedEquivalence

variable {S Op : Type} (act : Op → S → S) (D : Demand S)

/-- Bounded contextual equivalence, using the canonical word evaluator. -/
def EqUpTo (n : Nat) (x y : S) : Prop :=
  ∀ i w, w.length ≤ n → D.obs i (evalWord act w x) = D.obs i (evalWord act w y)

theorem eqUpTo_succ_iff (n : Nat) (x y : S) :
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

theorem eqUpTo_stable (n : Nat)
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

theorem eqUpTo_equivalence (n : Nat) : Equivalence (EqUpTo act D n) where
  refl _ _ _ _ := rfl
  symm h i w hw := (h i w hw).symm
  trans h k i w hw := (h i w hw).trans (k i w hw)

end BoundedEquivalence

section LiftKernel

variable {S Op R : Type} (act : Op → S → S) (D : Demand S) (q : S → R)

/-- Least adequate refinement retaining the original report distinctions.
This is a relation-level construction, not a finite search algorithm.
Static adequacy only: `liftKernel` need not be transition-stable
(see `stableLiftKernel`). -/
def liftKernel (x y : S) : Prop :=
  q x = q y ∧ equivD act D x y

theorem liftKernel_equivalence : Equivalence (liftKernel act D q) where
  refl x := ⟨rfl, equivD_refl act D x⟩
  symm h := ⟨h.1.symm, equivD_symm act D h.2⟩
  trans h k := ⟨h.1.trans k.1, equivD_trans act D h.2 k.2⟩

/-- Propositional wrapper (least-upper-bound form of the definition);
not a headline result. -/
theorem liftKernel_maximal (K : S → S → Prop)
    (preserve : ∀ x y, K x y → q x = q y)
    (adequate : ∀ x y, K x y → equivD act D x y)
    (x y : S) (h : K x y) : liftKernel act D q x y :=
  ⟨preserve x y h, adequate x y h⟩

theorem liftKernel_unchanged_iff :
    (∀ x y, q x = q y ↔ liftKernel act D q x y) ↔ Sound act D q := by
  constructor
  · intro h x y hq
    exact ((h x y).mp hq).2
  · intro h x y
    exact ⟨fun hq => ⟨hq, h x y hq⟩, fun hk => hk.1⟩



/-- Propositional wrapper: a lifted pair is adequate by definition. -/
theorem liftKernel_no_obstruction (x y : S) :
    ¬ (liftKernel act D q x y ∧ ¬ equivD act D x y) :=
  fun h => h.2 h.1.2

theorem liftKernel_witness_iff (x y : S) :
    (q x = q y ∧ ¬ liftKernel act D q x y) ↔
      (q x = q y ∧ ¬ equivD act D x y) :=
  ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩,
   fun h => ⟨h.1, fun e => h.2 e.2⟩⟩

/-- Propositional wrapper: conjunction absorption, not a theorem about
an implemented Lift operation or recursive refinement. -/
theorem liftKernel_idempotent (x y : S) :
    (liftKernel act D q x y ∧ equivD act D x y) ↔
      liftKernel act D q x y :=
  ⟨And.left, fun h => ⟨h, h.2⟩⟩

end LiftKernel

/-- Three-state countermodel: adequacy does not require report stability.
`smallDemand` is constant, so adequacy is degenerate by design; the
content is the stability failure. -/
def smallStep (_ : Unit) (x : Fin 3) : Fin 3 :=
  if x.val = 0 then 0 else 2

def smallReport (x : Fin 3) : Nat := if x.val = 2 then 1 else 0

def smallDemand : Demand (Fin 3) := reportDemand (fun _ => false)

private theorem smallStep_01_diff :
    smallReport (smallStep () 0) ≠ smallReport (smallStep () 1) := by decide

theorem small_sound_not_stable :
    Sound smallStep smallDemand smallReport ∧
      ¬ KernelStable smallStep smallReport := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  exact smallStep_01_diff (h () 0 1 rfl)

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

/-- Parallel nonzero representatives: same closed projective ray. -/
def rayCross (u v : Int × Int) : Prop :=
  u ≠ (0, 0) ∧ v ≠ (0, 0) ∧ u.1 * v.2 = u.2 * v.1

instance (u v : Int × Int) : Decidable (rayCross u v) :=
  inferInstanceAs (Decidable (u ≠ (0, 0) ∧ v ≠ (0, 0) ∧ u.1 * v.2 = u.2 * v.1))

theorem ray_controls_closed (r : Ray4) :
    rayCross ((rayVector r).1 + (rayVector r).2,
      (rayVector r).1 - (rayVector r).2) (rayVector (rayH r)) ∧
    rayCross ((rayVector r).2, (rayVector r).1) (rayVector (rayX r)) ∧
    rayCross ((rayVector r).1, -(rayVector r).2) (rayVector (rayZ r)) := by
  cases r <;> decide

def rayDemand : Demand Ray4 := reportDemand rayRead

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



/-- Propositional wrapper: exact repair invariant. Demoted from headline
status; it is conjunction rearrangement, not a repair construction. -/
theorem repair_exact {S : Type} (K E G : S → S → Prop)
    (preserve : ∀ x y, K x y → E x y → G x y)
    (adequate : ∀ x y, K x y → G x y → E x y)
    (x y : S) : (K x y ∧ G x y) ↔ (K x y ∧ E x y) :=
  ⟨fun h => ⟨h.1, adequate x y h.1 h.2⟩,
   fun h => ⟨h.1, preserve x y h.1 h.2⟩⟩

/-- Enumerate candidate words by length. No completeness assumption is hidden. -/
def wordsExact {Op : Type} (cs : List Op) : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => cs.flatMap (fun c => (wordsExact cs n).map (fun w => c :: w))

def wordsBounded {Op : Type} (cs : List Op) : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => wordsBounded cs n ++ wordsExact cs (n+1)

theorem mem_wordsExact_iff {Op : Type} (cs : List Op) (k : Nat) (w : List Op) :
    w ∈ wordsExact cs k ↔ w.length = k ∧ ∀ c ∈ w, c ∈ cs := by
  constructor
  · intro h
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
  · rintro ⟨rfl, hw⟩
    induction w with
    | nil => simp [wordsExact]
    | cons c ws ih =>
      have hc : c ∈ cs := hw c (List.mem_cons.mpr (Or.inl rfl))
      have ht : ws ∈ wordsExact cs ws.length :=
        ih (fun a ha => hw a (List.mem_cons.mpr (Or.inr ha)))
      simp only [List.length_cons, wordsExact, List.mem_flatMap, List.mem_map]
      exact ⟨c, hc, ws, ht, rfl⟩

private theorem wordsBounded_prefix {Op : Type} (cs : List Op)
    (k n : Nat) (hkn : k ≤ n) :
    ∃ rest : List (List Op), wordsBounded cs n = wordsBounded cs k ++ rest := by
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

theorem mem_wordsBounded_iff {Op : Type} (cs : List Op) (n : Nat) (w : List Op) :
    w ∈ wordsBounded cs n ↔ w.length ≤ n ∧ ∀ c ∈ w, c ∈ cs := by
  constructor
  · intro h
    induction n with
    | zero =>
      obtain ⟨hl, ha⟩ := (mem_wordsExact_iff cs 0 w).mp h
      exact ⟨Nat.le_of_eq hl, ha⟩
    | succ n ih =>
      simp only [wordsBounded, List.mem_append] at h
      rcases h with h | h
      · exact ⟨Nat.le_trans (ih h).1 (Nat.le_succ n), (ih h).2⟩
      · obtain ⟨hl, ha⟩ := (mem_wordsExact_iff cs (n+1) w).mp h
        exact ⟨Nat.le_of_eq hl, ha⟩
  · rintro ⟨hlen, hw⟩
    obtain ⟨rest, hpref⟩ := wordsBounded_prefix cs w.length n hlen
    rw [hpref]
    apply List.mem_append_left
    -- w ∈ wordsBounded cs w.length via exact block at its own length
    cases hlen' : w.length with
    | zero =>
      have : w = [] := List.length_eq_zero_iff.mp hlen'
      subst w
      simp [wordsBounded]
    | succ k =>
      show w ∈ wordsBounded cs k ++ wordsExact cs (k+1)
      apply List.mem_append_right
      exact (mem_wordsExact_iff cs (k+1) w).mpr ⟨hlen', hw⟩

section Search

variable {S Op : Type} (act : Op → S → S) (D : Demand S)
  [∀ i : D.idx, DecidableEq (D.out i)]

/-- Candidate (word, demand) pairs, ordered by word length. -/
private def searchCandidates (cs : List Op) (is : List D.idx) (n : Nat) :
    List (List Op × D.idx) :=
  (wordsBounded cs n).flatMap (fun w => is.map (fun i => (w, i)))

/-- Boolean distinction test for one candidate pair. -/
private def distinguishesBool (x y : S) (p : List Op × D.idx) : Bool :=
  decide (D.obs p.2 (evalWord act p.1 x) ≠ D.obs p.2 (evalWord act p.1 y))

/-- Bounded distinction search, ordered by word length. This is a
specification / small-fixture search: it eagerly materializes the bounded
candidate list, so it is not a scalable extraction procedure. Soundness,
completeness relative to the supplied lists, and shortest-witness
minimality are proved below. -/
def searchDistinction (cs : List Op) (is : List D.idx) (n : Nat) (x y : S) :
    Option (List Op × D.idx) :=
  (searchCandidates D cs is n).find? (distinguishesBool act D x y)

-- Choice-free existence: the core `List.isSome_find?` route passes through
-- `Classical.choice` in this toolchain, so existence is by induction.
private theorem find?_exists_of_mem {A : Type} (p : A → Bool)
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

private theorem find?_append_left_of_mem {A : Type} (p : A → Bool)
    (xs ys : List A) (a : A) (ha : a ∈ xs) (hp : p a = true) :
    (xs ++ ys).find? p = xs.find? p := by
  rw [List.find?_append]
  obtain ⟨b, hb⟩ := find?_exists_of_mem p xs a ha hp
  rw [hb]
  rfl

theorem searchDistinction_sound (cs : List Op) (is : List D.idx)
    (n : Nat) (x y : S) (w : List Op) (i : D.idx)
    (h : searchDistinction act D cs is n x y = some (w, i)) :
    w.length ≤ n ∧ (∀ c ∈ w, c ∈ cs) ∧ i ∈ is ∧
      D.obs i (evalWord act w x) ≠ D.obs i (evalWord act w y) := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [searchCandidates, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨v, hv, j, hj, he, hi⟩ := hm
  subst v
  subst j
  obtain ⟨hl, ha⟩ := (mem_wordsBounded_iff cs n w).mp hv
  exact ⟨hl, ha, hj, of_decide_eq_true hp⟩

/-- Completeness is relative to the supplied finite lists, not the ambient
types: the distinguishing word's controls and the demand index must be
listed. Exhaustive enumeration is required only for the `none`
characterization (`searchDistinction_none_iff_eqUpTo`). -/
theorem searchDistinction_complete (cs : List Op) (is : List D.idx)
    (n : Nat) (x y : S) (w : List Op) (i : D.idx)
    (hlen : w.length ≤ n) (hw : ∀ c ∈ w, c ∈ cs)
    (hi : i ∈ is)
    (hdiff : D.obs i (evalWord act w x) ≠ D.obs i (evalWord act w y)) :
    ∃ w' i', searchDistinction act D cs is n x y = some (w', i') := by
  have hb : w ∈ wordsBounded cs n := (mem_wordsBounded_iff cs n w).mpr ⟨hlen, hw⟩
  have hm : (w, i) ∈ searchCandidates D cs is n := by
    simp only [searchCandidates, List.mem_flatMap, List.mem_map]
    exact ⟨w, hb, i, hi, rfl⟩
  have hp : distinguishesBool act D x y (w, i) = true := decide_eq_true hdiff
  obtain ⟨⟨w', i'⟩, hf⟩ := find?_exists_of_mem _ _ _ hm hp
  exact ⟨w', i', hf⟩

/-- Shortest witness relative to the supplied control and demand lists. -/
theorem searchDistinction_minimal (cs : List Op) (is : List D.idx)
    (n : Nat) (x y : S) (wf : List Op) (jf : D.idx)
    (hf : searchDistinction act D cs is n x y = some (wf, jf))
    (w : List Op) (i : D.idx)
    (hw : ∀ c ∈ w, c ∈ cs) (hi : i ∈ is)
    (hdiff : D.obs i (evalWord act w x) ≠ D.obs i (evalWord act w y)) :
    wf.length ≤ w.length := by
  if hwn : w.length ≤ n then
    obtain ⟨rest, hpref⟩ := wordsBounded_prefix cs w.length n hwn
    have hb : w ∈ wordsBounded cs w.length :=
      (mem_wordsBounded_iff cs w.length w).mpr ⟨Nat.le_refl _, hw⟩
    have hm : (w, i) ∈ searchCandidates D cs is w.length := by
      simp only [searchCandidates, List.mem_flatMap, List.mem_map]
      exact ⟨w, hb, i, hi, rfl⟩
    have hp : distinguishesBool act D x y (w, i) = true := decide_eq_true hdiff
    have he : searchDistinction act D cs is n x y =
        searchDistinction act D cs is w.length x y := by
      unfold searchDistinction searchCandidates
      rw [hpref, List.flatMap_append]
      exact find?_append_left_of_mem _ _ _ (w, i) hm hp
    exact (searchDistinction_sound act D cs is w.length x y wf jf
      (he.symm.trans hf)).1
  else
    have hl := (searchDistinction_sound act D cs is n x y wf jf hf).1
    omega

theorem searchDistinction_none_iff_eqUpTo (cs : List Op) (is : List D.idx)
    (hcs : ∀ c : Op, c ∈ cs) (his : ∀ i : D.idx, i ∈ is)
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

end Search

/-- Sandwich fixture reuses the existing three-state transition. -/
def sandwichDemand : Demand (Fin 3) := reportDemand smallReport

instance : ∀ i : sandwichDemand.idx, DecidableEq (sandwichDemand.out i) :=
  fun _ => inferInstanceAs (DecidableEq Nat)

theorem sandwich_obstruction : ¬ Sound smallStep sandwichDemand smallReport := by
  intro h
  exact smallStep_01_diff (h 0 1 rfl () [()])

theorem sandwich_bound_zero :
    searchDistinction smallStep sandwichDemand [()] [()] 0 0 1 = none := by decide

theorem sandwich_bound_one :
    searchDistinction smallStep sandwichDemand [()] [()] 1 0 1 =
      some ([()], ()) := rfl

theorem search_empty_controls :
    searchDistinction smallStep sandwichDemand [] [()] 2 0 2 =
      some ([], ()) := rfl

theorem search_empty_demands :
    searchDistinction smallStep sandwichDemand [()] [] 2 0 1 = none := by decide

theorem search_duplicate_entries :
    searchDistinction smallStep sandwichDemand [(),()] [(),()] 1 0 1 =
      some ([()], ()) := rfl

private def minStep (c : Bool) (x : Fin 3) : Fin 3 :=
  if c then smallStep () x else x

theorem searchDistinction_minimal_fixture :
    searchDistinction minStep sandwichDemand [false, true] [()] 2 0 1 =
      some ([true], ()) := rfl

/-- A strictly finer lifted kernel exists for the sandwich report, while
the original report itself remains unsound. This does not exhibit an
intermediate refined report that remains unsound, and refinement alone
is not claimed to repair the obstruction. -/
theorem strict_lift_exists_for_unsound_report :
    (∀ x y, liftKernel smallStep sandwichDemand smallReport x y →
      smallReport x = smallReport y) ∧
    ¬ (∀ x y, smallReport x = smallReport y →
      liftKernel smallStep sandwichDemand smallReport x y) ∧
    ¬ Sound smallStep sandwichDemand smallReport := by
  refine ⟨fun _ _ h => h.1, ?_, sandwich_obstruction⟩
  intro h
  have h01 := h 0 1 rfl
  exact smallStep_01_diff (h01.2 () [()])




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


section StableLiftKernel

variable {S Op R : Type} (act : Op → S → S) (D : Demand S) (q : S → R)

/-- Transition-stable refinement: contextual equivalence for the union
demand. Distinct from static `liftKernel`; strict in general. -/
def stableLiftKernel (x y : S) : Prop :=
  equivD act (D.union (reportDemand q)) x y

theorem stableLiftKernel_refines_liftKernel (x y : S)
    (h : stableLiftKernel act D q x y) : liftKernel act D q x y :=
  ⟨h (Sum.inr ()) [], fun i w => h (Sum.inl i) w⟩

theorem stableLiftKernel_compat
    (c : Op) (x y : S) (h : stableLiftKernel act D q x y) :
    stableLiftKernel act D q (act c x) (act c y) :=
  equivD_congr act (D.union (reportDemand q)) h c

theorem stableLiftKernel_maximal (K : S → S → Prop)
    (hc : ∀ c x y, K x y → K (act c x) (act c y))
    (hq : ∀ x y, K x y → q x = q y)
    (hd : ∀ i x y, K x y → D.obs i x = D.obs i y)
    {x y : S} (h : K x y) : stableLiftKernel act D q x y := by
  apply equivD_maximal act (D.union (reportDemand q)) K hc _ h
  intro i a b hab
  cases i with
  | inl j => exact hd j a b hab
  | inr j => exact hq a b hab

end StableLiftKernel

theorem stableLiftKernel_strict_on_smallStep :
    liftKernel smallStep smallDemand smallReport 0 1 ∧
      ¬ stableLiftKernel smallStep smallDemand smallReport 0 1 := by
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_⟩
  intro h
  exact smallStep_01_diff (h (Sum.inr ()) [()])




/-! ## Axiom audit

Every public theorem in this module is audited below (40 declarations,
in declaration order). `canDecodeAll_iff_sound` is separated: its
realized-report decoder is constructed with `Classical.choice`. Every
other audited public theorem is choice-free (axioms subset of
`{propext, Quot.sound}`), as printed. -/

#print axioms canDecodeAll_iff_sound

#print axioms kernelStable_all_words
#print axioms kernelStable_and_readout_constant_sound
#print axioms q8_rotation_unsound
#print axioms gate_magnitude_unsound
#print axioms cycle_period_loss_unsound
#print axioms eqUpTo_succ_iff
#print axioms eqUpTo_stable
#print axioms eqUpTo_equivalence
#print axioms liftKernel_equivalence
#print axioms liftKernel_maximal
#print axioms liftKernel_unchanged_iff
#print axioms liftKernel_no_obstruction
#print axioms liftKernel_witness_iff
#print axioms liftKernel_idempotent
#print axioms small_sound_not_stable
#print axioms ray_controls_closed
#print axioms rayZX_stable
#print axioms rayZX_sound
#print axioms rayH_unsound
#print axioms repair_exact
#print axioms mem_wordsExact_iff
#print axioms mem_wordsBounded_iff
#print axioms searchDistinction_sound
#print axioms searchDistinction_complete
#print axioms searchDistinction_minimal
#print axioms searchDistinction_none_iff_eqUpTo
#print axioms sandwich_obstruction
#print axioms sandwich_bound_zero
#print axioms sandwich_bound_one
#print axioms search_empty_controls
#print axioms search_empty_demands
#print axioms search_duplicate_entries
#print axioms searchDistinction_minimal_fixture
#print axioms strict_lift_exists_for_unsound_report
#print axioms canDecodeAllFiber_iff_sound
#print axioms stableLiftKernel_refines_liftKernel
#print axioms stableLiftKernel_compat
#print axioms stableLiftKernel_maximal
#print axioms stableLiftKernel_strict_on_smallStep

end Aleph.FiniteControlDescent
