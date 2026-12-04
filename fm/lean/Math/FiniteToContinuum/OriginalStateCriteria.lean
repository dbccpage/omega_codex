import FiniteToContinuum.SourceRealizationBoundary

/-! OWE-10. Find a listed state using supplied comparison data. Specialize
identity-query completion to the countable ball tests of the original state
metric and separate its three source terms on the integer readout. -/
namespace FiniteToContinuum.OriginalStateCriteria

open DyadicDualThreads (Thread intThread thirdThread)
open SourceRealizationBoundary (Prefix)
open RetainedSourceRepair (TendsTo)

/-- The source supplies the comparison as data, including the coordinate
of a mismatch. Testing one additional finite prefix cannot decide this sum. -/
inductive Comparison (s t : Thread) : Type where
  | agrees (coordinates : ∀ j, s.t j = t.t j)
  | differs (j : Nat) (different : s.t j ≠ t.t j)

private def scan {X : Type u} (read : X → Thread) (t : Thread) (xs : List X)
    (compare : ∀ x ∈ xs, Comparison (read x) t) :
    Sum {x // x ∈ xs ∧ read x = t} {d // ∀ x ∈ xs, ¬ Prefix d (read x) t} :=
  match xs with
  | [] => .inr ⟨0, by simp⟩
  | y :: ys =>
    match compare y List.mem_cons_self with
    | .agrees agrees =>
      .inl ⟨y, List.mem_cons_self, WitnessedDifference.DyadicThreadTopologyPrices.Thread.ext agrees⟩
    | .differs j different =>
      match scan read t ys (fun x hx => compare x (List.mem_cons_of_mem y hx)) with
      | .inl found => .inl ⟨found.val, List.mem_cons_of_mem y found.property.1, found.property.2⟩
      | .inr ⟨d, rest⟩ => .inr ⟨max j d, by
          intro x hx agreement
          rcases List.mem_cons.mp hx with rfl | tail
          · exact different (agreement j (Nat.le_max_left _ _))
          · exact rest x tail (fun k hk => agreement k (Nat.le_trans hk (Nat.le_max_right _ _)))⟩

/-- Return an actual member of the given list. The finite-prefix witnesses
may stay in Prop: they only exclude the branch in which the whole list fails. -/
def listedSurvivor {X : Type u} (read : X → Thread) (t : Thread) (N : Nat) (xs : List X)
    (covers : ∀ x, Prefix N (read x) t → x ∈ xs)
    (possible : ∀ n, ∃ x, Prefix n (read x) t)
    (compare : ∀ x ∈ xs, Comparison (read x) t) : {x // x ∈ xs ∧ read x = t} :=
  match scan read t xs compare with
  | .inl result => result
  | .inr ⟨d, excludes⟩ => False.elim (by
      obtain ⟨x, agreement⟩ := possible (max N d)
      have listed := covers x (fun j hj => agreement j (Nat.le_trans hj (Nat.le_max_left _ _)))
      exact excludes x listed (fun j hj => agreement j (Nat.le_trans hj (Nat.le_max_right _ _))))

/-- The first candidate fails at coordinate 1; the second agrees everywhere.
Kernel reduction actually computes the returned Boolean. -/
private def boolRead (b : Bool) : Thread := if b then intThread 0 else intThread 1

example : (listedSurvivor boolRead (intThread 0) 0 [false, true]
    (fun b _ => by cases b <;> simp)
    (fun _ => ⟨true, fun _ _ => rfl⟩)
    (fun b _ => match b with
      | false => Comparison.differs 1 (by decide)
      | true => Comparison.agrees (fun _ => rfl))).val = true := rfl

/-- For an ordinary metric use the tests d(x,y) < 2^(-k) for k : Nat.
Other equivalent countable neighbourhood bases give the same sequential
argument. Keeping the tests explicit permits use with real-valued metrics
without imposing a real-number library on this Lean-core development. -/
abbrev BallTests (X : Type u) := Nat → X → X → Prop

def StateCauchy {X : Type u} (near : BallTests X) (xs : Nat → X) : Prop :=
  ∀ k, ∃ M, ∀ a b, M ≤ a → M ≤ b → near k (xs a) (xs b)

def StateLimit {X : Type u} (near : BallTests X) (xs : Nat → X) (x : X) : Prop :=
  ∀ k, ∃ M, ∀ a, M ≤ a → near k (xs a) x

def CompleteStates {X : Type u} (near : BallTests X) : Prop :=
  ∀ xs, StateCauchy near xs → ∃ x : X, StateLimit near xs x

/-- Continuity at each x of each finite, discrete-valued reading. -/
def ContinuousReadings {X : Type u} (near : BallTests X) (read : X → Thread) : Prop :=
  ∀ x j, ∃ k, ∀ y, near k y x → (read y).t j = (read x).t j

/-- The identity query's relative-control term. One depth must work for
all pairs of actual states at the specified state tolerance. -/
def ShrinkingFibres {X : Type u} (near : BallTests X) (read : X → Thread) : Prop :=
  ∀ k, ∃ n, ∀ x y, (read x).t n = (read y).t n → near k x y

theorem cauchy_from_readings {X : Type u} {near : BallTests X} {read : X → Thread}
    (shrinks : ShrinkingFibres near read) {xs : Nat → X} {t : Thread}
    (approximates : TendsTo read xs t) : StateCauchy near xs := by
  intro k
  obtain ⟨n, small⟩ := shrinks k
  obtain ⟨M, stable⟩ := approximates n
  exact ⟨M, fun a b ha hb => small _ _ ((stable a ha).trans (stable b hb).symm)⟩

/-- Identity-query PC-1 on the original X: the actual state limit realizes
the thread. Each finite reading transports the limit back to that coordinate. -/
theorem identity_query_stream {X : Type u} {near : BallTests X} {read : X → Thread}
    (complete : CompleteStates near) (continuous : ContinuousReadings near read)
    (shrinks : ShrinkingFibres near read) {xs : Nat → X} {t : Thread}
    (approximates : TendsTo read xs t) : ∃ x : X, StateLimit near xs x ∧ read x = t := by
  obtain ⟨x, limit⟩ := complete xs (cauchy_from_readings shrinks approximates)
  refine ⟨x, limit, WitnessedDifference.DyadicThreadTopologyPrices.Thread.ext ?_⟩
  intro j
  obtain ⟨k, preserves⟩ := continuous x j
  obtain ⟨a, close⟩ := limit k
  obtain ⟨b, stable⟩ := approximates j
  exact (preserves _ (close (max a b) (Nat.le_max_left _ _))).symm.trans
    (stable (max a b) (Nat.le_max_right _ _))

/-- With prefix existence only in Prop, choosing an approximation stream is
the additional countable choice step. No global density assumption is used. -/
theorem identity_query_prefixes {X : Type u} {near : BallTests X} {read : X → Thread}
    (complete : CompleteStates near) (continuous : ContinuousReadings near read)
    (shrinks : ShrinkingFibres near read) (t : Thread)
    (possible : ∀ n, ∃ x, Prefix n (read x) t) : ∃ x : X, read x = t := by
  let xs := fun n => Classical.choose (possible n)
  have approximates : TendsTo read xs t := fun j =>
    ⟨j, fun m hm => Classical.choose_spec (possible m) j hm⟩
  obtain ⟨x, _, eq⟩ := identity_query_stream complete continuous shrinks approximates
  exact ⟨x, eq⟩

/-- At the metric interface, closeness is d(x,y) < radius(k). With
positive dyadic radii in a separated real metric the last hypothesis is the
usual separation property. A supplied approximation stream then determines
a unique original state for this thread, even with only pointwise reading
continuity. No choice of representatives for other threads is required. -/
theorem identity_query_metric {X : Type u} {D : Type v} [LT D]
    (dist : X → X → D) (radius : Nat → D) (read : X → Thread)
    (complete : CompleteStates (fun k x y => dist x y < radius k))
    (continuous : ContinuousReadings (fun k x y => dist x y < radius k) read)
    (shrinks : ShrinkingFibres (fun k x y => dist x y < radius k) read)
    (separated : ∀ x y, (∀ k, dist x y < radius k) → x = y)
    {xs : Nat → X} {t : Thread} (approximates : TendsTo read xs t) :
    ∃ x : X, read x = t ∧ ∀ y, read y = t → y = x := by
  obtain ⟨x, _, eq⟩ := identity_query_stream complete continuous shrinks approximates
  refine ⟨x, eq, fun y hy => separated y x ?_⟩
  intro k
  obtain ⟨n, small⟩ := shrinks k
  apply small y x
  rw [eq, hy]

/-- Closed dyadic prefix balls: congruence modulo 2^k. -/
def intPrefixBalls (k : Nat) (a b : Int) : Prop := (intThread a).t k = (intThread b).t k

/-- The inverse-of-three stream is Cauchy on the integer prefix metric.
Continuity and shrinking both hold. Completeness would give 3m = 1. -/
theorem integer_prefix_metric :
    ContinuousReadings intPrefixBalls intThread ∧ ShrinkingFibres intPrefixBalls intThread ∧
    ¬ CompleteStates intPrefixBalls := by
  have continuous : ContinuousReadings intPrefixBalls intThread := fun _ j => ⟨j, fun _ h => h⟩
  have shrinks : ShrinkingFibres intPrefixBalls intThread := fun k => ⟨k, fun _ _ h => h⟩
  refine ⟨continuous, shrinks, ?_⟩
  intro complete
  have approx := RetainedSourceRepair.inverse_three_excludes_integer_repair.1
  obtain ⟨m, _, eq⟩ := identity_query_stream complete continuous shrinks approx
  exact DyadicDualThreads.third_thread_not_integer m (congrArg Thread.t eq)

/-- The discrete integer metric gives equality at every dyadic open-ball
scale. The states 0 and 2^n agree at depth n and remain a unit apart. -/
theorem integer_discrete_metric :
    CompleteStates (fun _ (a b : Int) => a = b) ∧
    ContinuousReadings (fun _ (a b : Int) => a = b) intThread ∧
    ¬ ShrinkingFibres (fun _ (a b : Int) => a = b) intThread := by
  refine ⟨?_, fun _ j => ⟨0, fun _ eq => congrArg (fun z => (intThread z).t j) eq⟩, ?_⟩
  · intro xs cauchy
    obtain ⟨M, stable⟩ := cauchy 0
    exact ⟨xs M, fun _ => ⟨M, fun a ha => stable a M ha (Nat.le_refl _)⟩⟩
  · intro shrinks
    obtain ⟨n, collapses⟩ := shrinks 0
    have identical : (intThread 0).t n = (intThread ((2 : Int)^n)).t n := by
      simp [intThread]
    have impossible := collapses _ _ identical
    have positive : 0 < (2 : Int)^n := Int.pow_pos (by decide : (0 : Int) < 2)
    omega

#print axioms listedSurvivor
#print axioms cauchy_from_readings
#print axioms identity_query_stream
#print axioms identity_query_prefixes
#print axioms identity_query_metric
#print axioms integer_prefix_metric
#print axioms integer_discrete_metric

end FiniteToContinuum.OriginalStateCriteria
