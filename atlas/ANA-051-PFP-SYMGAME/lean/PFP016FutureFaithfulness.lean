import Aleph.«0.2.3.1.5.FutureFaithfulCompression»
import Aleph.«0.2.3.1.2.ObservationalAdequacy»

/-!
# PFP 016 — FutureFaithfulness
Source: `ANA-050-PFP/016_pfp_future_faithful_compression_and_cost/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: deb2a95a13f2f4288ae52f2b81fa59ff83607a79
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

The core owner supplies stability, refinement and coarseness at a fixed point.
Below, finite comparison uses the actual iterates and a shared class-count
bound. No positivity is required for refinement. Simple-path optimization
and execution of external implementations remain separate obligations.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.Stable
#check Aleph.Discovery.Pfp.Descends
#check Aleph.Discovery.Pfp.stable_of_descends
#check Aleph.Discovery.Pfp.descends_of_stable_with_section
#check Aleph.Discovery.Pfp.descends_unique_on_image
#check Aleph.Discovery.Pfp.stable_word
#check Aleph.Discovery.Pfp.stable_resolution_costs
#check Aleph.Discovery.Pfp.futureEq_iff_all_horizons
#check Aleph.Discovery.Pfp.profile_faithful
#check Aleph.Discovery.Pfp.profile_coarsest
#check Aleph.Discovery.Pfp.coarsest_kernel_unique
#check Aleph.Discovery.Pfp.refineStep_refines
#check Aleph.Discovery.Pfp.faithful_refines_refineReport
#check Aleph.Discovery.Pfp.stabilized_refineReport_stable
#check Aleph.Discovery.Pfp.stabilized_refineReport_coarsest
#check Aleph.Discovery.Pfp.output_only_not_faithful
#check Aleph.Discovery.Pfp.enablement_not_faithful
#check Aleph.Discovery.Pfp.fewest_operations_not_cheapest

namespace PFPReview.F016

open Aleph.Discovery.Pfp

/-- Regression for Muse's over-strong stability definition: two states
have different stored costs, but neither enables the action. Their
quotient is legitimate under the paper's enabled-cost-only criterion. -/
def disabledTable : FutureTable Bool Unit Bool where
  label := fun _ => false
  step := fun _ _ => none
  cost := fun _ x => if x then 1 else 2

theorem disabled_cost_does_not_refine :
    Stable disabledTable (fun _ => ()) := by
  intro x y _
  refine ⟨rfl,fun a => ⟨rfl,?_⟩⟩
  intro hx
  simp [disabledTable] at hx

theorem disabled_costs_can_differ :
    disabledTable.cost () true ≠ disabledTable.cost () false := by decide

/-- §3: numeric bound on proper splits of a nonempty finite state set.
The finite refinement proof below supplies a bound for the concrete iterates. -/
theorem proper_split_ceiling (n initial proper : Nat)
    (hinit : 1 ≤ initial) (hcap : initial + proper ≤ n) :
    proper ≤ n - 1 := by omega

end PFPReview.F016

namespace Aleph.Discovery.Pfp
open ObservationalAdequacy
variable {m k : Nat} {L W : Type} [DecidableEq L] [DecidableEq W]
  (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W)

/-- The action component is finite. No enumeration of possible costs is needed. -/
def splitEq : (n : Nat) → DecidableEq (refineIter T q n)
  | 0 => inferInstanceAs (DecidableEq W)
  | n+1 =>
    letI := splitEq n
    letI : DecidableEq (Fin k → Option (refineIter T q n) × Option Rat) :=
      fun _ _ => decidable_of_iff' _ funext_iff
    inferInstanceAs (DecidableEq (L × refineIter T q n ×
      (Fin k → Option (refineIter T q n) × Option Rat)))

/-- By the class deficit the actual PFP iteration has stopped splitting.
Equality across stages is kernel inclusion, since the codomains change. -/
theorem finite_fixed (d : Nat) (hd : m - classCount q ≤ d) :
    Refines (refineReport T q d) (refineReport T q (d+1)) := by
  letI : ∀ n, DecidableEq (refineIter T q n) := splitEq T q
  let f := refineReport T q
  obtain ⟨j,hj,fixed⟩ := finite_refinement_bound (C := refineIter T q) f
    (fun n _ _ => refineReport_monotone T q n)
  have faithful := (stabilized_refineReport_coarsest T q j fixed).1
  have back : Refines (f d) (f j) := by
    have le : j ≤ d := Nat.le_trans hj hd
    clear hd
    induction le with
    | refl => exact fun _ _ e => e
    | @step n _ ih => exact fun x y h => ih x y (refineReport_monotone T q n h)
  exact fun x y e => faithful_refines_refineReport T q _ faithful (d+1) x y (back x y e)

/-- Compare a finite pair for all words. The report must carry labels
for the converse direction of the specification below. -/
def sameFuture (x y : Fin m) : Bool :=
  let d := m - classCount q
  letI := splitEq T q d
  decide (refineReport T q d x = refineReport T q d y)

/-- This test answers the merge question even when q omits labels. -/
theorem mergeable_iff (x y : Fin m) :
    sameFuture T q x y = true ↔
      ∃ (Z : Type) (r : Fin m → Z), Faithful T q r ∧ r x = r y := by
  let d := m - classCount q
  have least := stabilized_refineReport_coarsest T q d (finite_fixed T q d (Nat.le_refl _))
  unfold sameFuture
  simp only [decide_eq_true_eq]
  exact ⟨fun e => ⟨_, _, least.1, e⟩, fun ⟨Z,r,h,e⟩ => least.2 Z r h x y e⟩

/-- The fixed points of the finite kernel normalization are exactly the stable reports. -/
theorem stable_iff_fixed :
    Stable T q ↔ ∀ x y, sameFuture T q x y = true ↔ q x = q y := by
  constructor
  · intro h x y
    rw [mergeable_iff]
    exact ⟨fun ⟨_,_,f,e⟩ => f.1 x y e, fun e => ⟨_, q, ⟨fun _ _ a => a, h⟩, e⟩⟩
  · intro h x y e
    obtain ⟨_,_,f,a⟩ := (mergeable_iff T q x y).mp ((h x y).mpr e)
    refine ⟨(f.2 x y a).1, fun b => ⟨?_, ((f.2 x y a).2 b).2⟩⟩
    have s := ((f.2 x y a).2 b).1
    cases hx : T.step b x <;> cases hy : T.step b y <;>
      simp [hx, hy] at s ⊢
    exact f.1 _ _ s

/-- On a fixed table the two normalized kernels can be intersected directly.
Neither raw demand needs to include the label. -/
theorem sameFuture_joint {V : Type} [DecidableEq V] (p : Fin m → V) (x y : Fin m) :
    sameFuture T (fun i => (q i,p i)) x y = (sameFuture T q x y && sameFuture T p x y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, mergeable_iff, mergeable_iff, mergeable_iff]
  constructor
  · rintro ⟨Z,r,⟨f,s⟩,e⟩
    exact ⟨⟨Z,r,⟨fun i j a => congrArg Prod.fst (f i j a),s⟩,e⟩,
           ⟨Z,r,⟨fun i j a => congrArg Prod.snd (f i j a),s⟩,e⟩⟩
  · rintro ⟨⟨_,r,hr,er⟩,⟨_,s,hs,es⟩⟩
    refine ⟨_,fun i => (r i,s i),⟨fun i j e => Prod.ext
      (hr.1 i j (congrArg Prod.fst e)) (hs.1 i j (congrArg Prod.snd e)),?_⟩,Prod.ext er es⟩
    intro i j e
    have u := hr.2 i j (congrArg Prod.fst e)
    have v := hs.2 i j (congrArg Prod.snd e)
    refine ⟨u.1, fun a => ⟨?_, (u.2 a).2⟩⟩
    have l := (u.2 a).1
    have h := (v.2 a).1
    cases hi : T.step a i <;> cases hj : T.step a j <;> simp [hi, hj] at l h ⊢
    exact ⟨l,h⟩

theorem sameFuture_iff (labels : Refines q T.label) (x y : Fin m) :
    sameFuture T q x y = true ↔ FutureEq T q x y := by
  rw [mergeable_iff]
  exact ⟨fun ⟨_,r,f,e⟩ => faithful_kernel_futureEq T q r f e, fun h =>
    ⟨_, _, profile_faithful T q labels, (profile_kernel_iff_futureEq T q x y).mpr h⟩⟩

/-- Prefix agreement supplies the enabled first cost. Cancel it to
compare suffixes. A refused word has no accumulated cost. -/
theorem horizon_refines {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (labels : Refines q T.label) (n : Nat) (x y : X) (h : HorizonEq T q n x y) :
    refineReport T q n x = refineReport T q n y := by
  induction n generalizing x y with
  | zero => exact (horizonEq_zero_iff T q x y).mp h
  | succ n ih =>
    have prev := ih x y (horizonEq_mono T q h)
    refine Prod.ext (labels x y (refineReport_refines_initial T q n x y prev))
      (Prod.ext prev (funext fun a => ?_))
    have first := h [a] (Nat.succ_le_succ (Nat.zero_le _))
    cases hx : T.step a x <;> cases hy : T.step a y <;>
      simp [runWord, wordCost, hx, hy, Rat.add_zero] at first
    · simp [refineReport, refineStep, hx, hy]
    · rename_i u v
      have c := first.2
      have next : HorizonEq T q n u v := by
        intro w hw
        have hw' := h (a :: w) (Nat.succ_le_succ hw)
        simp only [runWord, wordCost, hx, hy, c] at hw'
        exact ⟨hw'.1, (Option.map_inj_right (f := fun z => T.cost a y + z)
          (fun _ _ => Rat.add_left_cancel _)).mp hw'.2⟩
      simp [refineReport, refineStep, hx, hy, c, ih u v next]

theorem horizon_complete (labels : Refines q T.label) (x y : Fin m) :
    HorizonEq T q (m - classCount q) x y ↔ FutureEq T q x y := by
  constructor
  · intro h
    apply (sameFuture_iff T q labels x y).mp
    unfold sameFuture
    simp only [decide_eq_true_eq]
    exact horizon_refines T q labels _ x y h
  · exact fun h w _ => h w

end Aleph.Discovery.Pfp

#print axioms Aleph.Discovery.ObservationalAdequacy.finite_refinement_bound
#print axioms Aleph.Discovery.Pfp.splitEq
#print axioms Aleph.Discovery.Pfp.finite_fixed
#print axioms Aleph.Discovery.Pfp.sameFuture
#print axioms Aleph.Discovery.Pfp.mergeable_iff
#print axioms Aleph.Discovery.Pfp.stable_iff_fixed
#print axioms Aleph.Discovery.Pfp.sameFuture_joint
#print axioms Aleph.Discovery.Pfp.sameFuture_iff
#print axioms Aleph.Discovery.Pfp.horizon_refines
#print axioms Aleph.Discovery.Pfp.horizon_complete

namespace PFPReview.F016
open Aleph.Discovery.Pfp

/-- The only proper split on two points separates both points. -/
theorem two_no_break {A L R : Type} (T : FutureTable (Fin 2) A L) (r : Fin 2 → R)
    (h : r 0 ≠ r 1) : Stable T r := by
  apply stable_of_injective
  intro i j e
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rfl
  · exact (h e).elim
  · exact (h e.symm).elim
  · rfl

/-- Two strict splits are necessary. States 1,2 first differ on 00. -/
def countdown : FutureTable (Fin 3) (Fin 1) Unit :=
  ⟨fun _ => (), fun _ i => if i = 0 then none else some (i - 1), fun _ _ => 1/3⟩

theorem delayed_refusal :
    refineReport countdown (fun _ => ()) 1 1 = refineReport countdown (fun _ => ()) 1 2 ∧
    wordCost countdown [0,0] 1 = none ∧ wordCost countdown [0,0] 2 = some (2/3) ∧
    sameFuture countdown (fun _ => ()) 1 2 = false := by
  refine ⟨Prod.ext rfl (Prod.ext rfl (funext fun _ => rfl)), by decide +kernel⟩

end PFPReview.F016
#print axioms PFPReview.F016.two_no_break
#print axioms PFPReview.F016.delayed_refusal
