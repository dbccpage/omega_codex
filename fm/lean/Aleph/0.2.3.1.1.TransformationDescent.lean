import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Aleph.Discovery.TransformationDescent

Source: fm/lean/Aleph/Discovery/TransformationDescent.lean at
a2c2f1b4a79d8e17366a97be9cce8bcc37ae1ebd.
AuthorityEffect: None.

Common transformation-descent interface unifying observational adequacy
(Campaign 1) and partition-word append congruences (Campaign 2).
Uses `Aleph.Obstruction.{FiberConstant, RealizedReportFiber, Image, compress, Recoverable}`
directly (no forward `0.2.4.9.0` or upward `1.1.0.0.198` imports; `word_behavior_iff`
moved to `1.1.0.0.198.FiniteDistinction`).
-/

set_option autoImplicit false

namespace Aleph.Discovery.TransformationDescent

open Aleph.Obstruction
abbrev O := @Aleph.Obstruction.O
abbrev Descends {X R : Type} (p : X → R) (t : X → X) :=
  Aleph.Obstruction.Factors p (p ∘ t)
abbrev Adequate {X R : Type} (p : X → R) (t : X → X) :=
  FiberConstant p (p ∘ t)

theorem adequate_iff_fiberConstant {X R : Type} (p : X → R) (t : X → X) :
    Adequate p t ↔ FiberConstant p (p ∘ t) := Iff.rfl

def FamilyAdequate {X R : Type} (p : X → R) (Tfam : (X → X) → Prop) : Prop :=
  ∀ t, Tfam t → Adequate p t

def BehavioralEquiv {X R : Type} (p : X → R) (Tfam : (X → X) → Prop) (a b : X) : Prop :=
  ∀ t, Tfam t → p (t a) = p (t b)

theorem obstruction_blocks_descent {X R : Type} (p : X → R) (t : X → X) {a b : X}
    (h : O p (fun x => p (t x)) a b) : ¬ Descends p t :=
  Aleph.Obstruction.O_blocks_factors p (p ∘ t) h

theorem descends_implies_adequate {X R : Type} (p : X → R) (t : X → X)
    (h : Descends p t) : Adequate p t := by
  obtain ⟨f, hf⟩ := h
  intro x y eq
  exact (hf x).symm.trans ((congrArg f eq).trans (hf y))

theorem behavioralEquiv_refines_base {X R : Type} (p : X → R) (Tfam : (X → X) → Prop)
    (hid : Tfam id) {a b : X} (h : BehavioralEquiv p Tfam a b) : p a = p b :=
  h id hid

/-- When `Tfam` is closed under composition, `BehavioralEquiv p Tfam` is `Tfam`-adequate. -/
theorem behavioralEquiv_adequate {X R : Type} (p : X → R) (Tfam : (X → X) → Prop)
    (hcomp : ∀ t1 t2, Tfam t1 → Tfam t2 → Tfam (fun x => t1 (t2 x))) :
    ∀ t, Tfam t → ∀ a b, BehavioralEquiv p Tfam a b →
      BehavioralEquiv p Tfam (t a) (t b) := by
  intro t ht a b hab u hu
  exact hab (fun x => u (t x)) (hcomp u t hu ht)

/-- Universal property: any `Tfam`-adequate refinement `rho` of `p` refines `BehavioralEquiv p Tfam`. -/
theorem behavioralEquiv_coarsest {X R S : Type}
    (p : X → R) (Tfam : (X → X) → Prop) (rho : X → S)
    (href : ∀ a b, rho a = rho b → p a = p b)
    (hadeq : ∀ t, Tfam t → Adequate rho t) :
    ∀ a b, rho a = rho b → BehavioralEquiv p Tfam a b := by
  intro a b hab t ht
  exact href (t a) (t b) (hadeq t ht a b hab)

/-- Evaluate every transformation in the declared family. -/
def behavioralProfile {X R : Type} (p : X → R) (family : (X → X) → Prop) (x : X) :
    {t // family t} → R := fun t => p (t.val x)

theorem profile_eq_iff {X R : Type} (p : X → R) (family : (X → X) → Prop) (x y : X) :
    behavioralProfile p family x = behavioralProfile p family y ↔
      BehavioralEquiv p family x y :=
  ⟨fun h t ht => congrFun h ⟨t, ht⟩, fun h => funext fun t => h t.val t.property⟩

theorem profile_adequate {X R : Type} (p : X → R) (family : (X → X) → Prop)
    (comp : ∀ f g, family f → family g → family (f ∘ g)) :
    FamilyAdequate (behavioralProfile p family) family := by
  intro t ht x y eq
  exact (profile_eq_iff p family (t x) (t y)).mpr
    (behavioralEquiv_adequate p family comp t ht x y ((profile_eq_iff p family x y).mp eq))

theorem profile_recoverable_from_adequate {X R S : Type}
    (p : X → R) (family : (X → X) → Prop) (q : X → S)
    (refines : FiberConstant q p) (adequate : FamilyAdequate q family) :
    Recoverable q (behavioralProfile p family) :=
  (recoverable_iff_fiber_constant q _).mpr fun x y h =>
    (profile_eq_iff p family x y).mpr (behavioralEquiv_coarsest p family q refines adequate x y h)

/-- The base report is recovered by evaluation at the identity. -/
theorem profile_recovers_base {X R : Type} (p : X → R) (family : (X → X) → Prop)
    (identity : family id) : Aleph.Obstruction.Factors (behavioralProfile p family) p :=
  ⟨fun profile => profile ⟨id, identity⟩, fun _ => rfl⟩

/-- The quotient action is computed from a representative by elimination. -/
def quotientStep {X R : Type} (p : X → R) (t : X → X) (h : Adequate p t) :
    Image p → Image p :=
  Quot.lift (fun x => compress p (t x)) (fun _ _ e => Quot.sound (h _ _ e))

theorem quotientStep_unique {X R : Type} (p : X → R) (t : X → X) (h : Adequate p t)
    (f : Image p → Image p) (hf : ∀ x, f (compress p x) = compress p (t x)) :
    f = quotientStep p t h := by
  funext q
  induction q using Quot.ind with
  | mk x => exact hf x

/-- The realized report quotient has an induced endomorphism precisely when
the transition respects the fibers. Evaluation uses quotient elimination. -/
theorem adequate_iff_quotient {X R : Type} (p : X → R) (t : X → X) :
    Adequate p t ↔ ∃ f : Image p → Image p, ∀ x, f (compress p x) = compress p (t x) := by
  constructor
  · intro h
    exact ⟨quotientStep p t h, fun _ => rfl⟩
  · rintro ⟨f, hf⟩ x y e
    let read : Image p → R := Quot.lift p (fun _ _ eq => eq)
    exact congrArg read ((hf x).symm.trans ((congrArg f (Quot.sound e)).trans (hf y)))

def iter {X : Type} (T : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iter T n (T x)

def IterFamily {X : Type} (T : X → X) (f : X → X) := ∃ n, f = iter T n

theorem iterFamily_has_id {X : Type} (T : X → X) : IterFamily T id := ⟨0, rfl⟩

theorem iter_add {X : Type} (t : X → X) (m n : Nat) (x : X) :
    iter t (m+n) x = iter t m (iter t n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (t x)

theorem iterFamily_comp {X : Type} {t f g : X → X}
    (hf : IterFamily t f) (hg : IterFamily t g) : IterFamily t (f ∘ g) := by
  obtain ⟨m,rfl⟩ := hf
  obtain ⟨n,rfl⟩ := hg
  exact ⟨m+n, funext (fun x => (iter_add t m n x).symm)⟩

def WordContextFamily (f : List Nat → List Nat) :=
  ∃ l r : List Nat, f = fun w => l ++ w ++ r

theorem wordContext_id : WordContextFamily id := ⟨[], [], by funext w; simp⟩

theorem wordContext_comp {f g} (hf : WordContextFamily f) (hg : WordContextFamily g) :
    WordContextFamily (f ∘ g) := by
  obtain ⟨l,r,rfl⟩ := hf
  obtain ⟨a,b,rfl⟩ := hg
  exact ⟨l ++ a, b ++ r, by funext w; simp [List.append_assoc]⟩

/-- Finite words of admitted updates realize the Wd2 behavioral kernel (relocated to `1.1.0.0.198.FiniteDistinction`). -/

theorem projected_commutes {X R : Type} (p : X → R) (i : R → X)
    (sectionEq : ∀ r, p (i r) = r) (t : X → X) (h : Adequate p t) (x : X) :
    p (t (i (p x))) = p (t x) := h _ _ (sectionEq _)

theorem projected_comp {X R : Type} (p : X → R) (i : R → X)
    (sectionEq : ∀ r, p (i r) = r) (f g : X → X) (hf : Adequate p f) (r : R) :
    p (f (i (p (g (i r))))) = p ((f ∘ g) (i r)) :=
  projected_commutes p i sectionEq f hf _

/-- Swap fixes every diagonal representative, so projected iterates compose
at every depth. Off-diagonal pairs with the same first bit split in one step. -/
theorem representative_counterexample :
    (∀ m n (r : Bool), (iter Prod.swap (m+n) (r,r)).1 =
      (iter Prod.swap m ((iter Prod.swap n (r,r)).1, (iter Prod.swap n (r,r)).1)).1) ∧
    O Prod.fst (fun x : Bool × Bool => x.swap.1) (false,false) (false,true) := by
  have diag (n : Nat) (r : Bool) : iter Prod.swap n (r,r) = (r,r) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  exact ⟨fun m n r => by simp [diag], rfl, by decide⟩

/-- A stable stage exists when each nonstable step strictly increases a
bounded rank. The rank and decidability are supplied independently of the
meaning of a stable stage. -/
theorem bounded_rank_stabilizes (rank : Nat → Nat) (bound : Nat)
    (stable : Nat → Prop) [DecidablePred stable]
    (bounded : ∀ n, rank n ≤ bound)
    (increases : ∀ n, ¬ stable n → rank n < rank (n + 1)) :
    ∃ n, n ≤ bound - rank 0 ∧ stable n := by
  let limit := bound - rank 0
  have seek (fuel n : Nat) (enough : bound - rank n ≤ fuel) :
      ∃ k, k ≤ n + fuel ∧ stable k := by
    induction fuel generalizing n with
    | zero =>
      by_cases h : stable n
      · exact ⟨n, by omega, h⟩
      · have := increases n h
        have := bounded (n + 1)
        omega
    | succ fuel ih =>
      by_cases h : stable n
      · exact ⟨n, by omega, h⟩
      · have := increases n h
        obtain ⟨k, hk, hs⟩ := ih (n + 1) (by omega)
        exact ⟨k, by omega, hs⟩
  simpa using seek limit 0 (Nat.le_refl _)

/-- Each iterate lies above the start and below every fixed point above
the start in the supplied preorder. To conclude least fixed point, one
must also establish that this particular iterate is fixed. For a join
step, inflation follows from the left upper-bound law. Monotonicity follows
from monotonicity of both the join and the added observations. -/
theorem stable_iterate_least {X : Type} (le : X → X → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (refl : ∀ x, le x x)
    (step : X → X) (inflates : ∀ x, le x (step x))
    (mono : ∀ {x y}, le x y → le (step x) (step y))
    (start : X) (n : Nat) :
    le start (iter step n start) ∧
      ∀ y, le start y → step y = y → le (iter step n start) y := by
  constructor
  · induction n generalizing start with
    | zero => exact refl start
    | succ n ih => exact trans (inflates start) (ih (step start))
  · intro y above fixed
    induction n generalizing start with
    | zero => exact above
    | succ n ih => exact ih (step start) (fixed ▸ mono above)

theorem successor_has_no_stable_stage (n : Nat) : iter Nat.succ (n + 1) 0 ≠ iter Nat.succ n 0 := by
  have iterate (m x : Nat) : iter Nat.succ m x = m + x := by
    induction m generalizing x with
    | zero => simp [iter]
    | succ m ih => simp only [iter, ih]; omega
  rw [iterate, iterate]
  omega

/-- Inflationary iteration alone can reach a fixed point above a smaller
fixed point. The points here are ordered by the usual order on Fin 3. -/
theorem nonmonotone_fixed_point_counterexample :
    ∃ step : Fin 3 → Fin 3, (∀ x, x ≤ step x) ∧
      step 0 = 2 ∧ step 2 = 2 ∧ step 1 = 1 := by
  refine ⟨fun x => if x = 0 then 2 else x, ?_, by decide, by decide, by decide⟩
  decide

#print axioms behavioralEquiv_adequate
#print axioms behavioralEquiv_coarsest
#print axioms bounded_rank_stabilizes
#print axioms stable_iterate_least
#print axioms profile_recoverable_from_adequate
#print axioms quotientStep_unique
#print axioms adequate_iff_quotient
#print axioms projected_comp
#print axioms representative_counterexample
end Aleph.Discovery.TransformationDescent

/-! ## Public theorem axiom census -/

#print axioms Aleph.Discovery.TransformationDescent.adequate_iff_fiberConstant
#print axioms Aleph.Discovery.TransformationDescent.behavioralEquiv_refines_base
#print axioms Aleph.Discovery.TransformationDescent.descends_implies_adequate
#print axioms Aleph.Discovery.TransformationDescent.iterFamily_comp
#print axioms Aleph.Discovery.TransformationDescent.iterFamily_has_id
#print axioms Aleph.Discovery.TransformationDescent.iter_add
#print axioms Aleph.Discovery.TransformationDescent.nonmonotone_fixed_point_counterexample
#print axioms Aleph.Discovery.TransformationDescent.obstruction_blocks_descent
#print axioms Aleph.Discovery.TransformationDescent.profile_adequate
#print axioms Aleph.Discovery.TransformationDescent.profile_eq_iff
#print axioms Aleph.Discovery.TransformationDescent.profile_recovers_base
#print axioms Aleph.Discovery.TransformationDescent.projected_commutes
#print axioms Aleph.Discovery.TransformationDescent.successor_has_no_stable_stage
#print axioms Aleph.Discovery.TransformationDescent.wordContext_comp
#print axioms Aleph.Discovery.TransformationDescent.wordContext_id
