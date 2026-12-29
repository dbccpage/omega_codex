import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.2.4.17.0.SharedReportRanking»
import Aleph.«0.2.4.18.0.WholeFiberAcceptance»
import Aleph.«0.4.1.5.0.ProjectionVisibility»

/-!
Breuer (1995) Prop. 1, ANA-006 §1–5, ANA-008 §7.4, ANA-668 C03–05.
Terms: deterministic self-updates, supplied permission and strict preference,
fixed report interface, stationary policies. AuthorityEffect: None.
-/
namespace Aleph.EmbeddedImprovement
open WholeFiberAcceptance SharedReportRanking ProjectionVisibility

variable {X R A : Type}

/-- Breuer (1995), Prop. 1. Proper inclusion supplies the collision.
Meshing requires each inferred state to restrict to the displayed record. -/
theorem breuer (r : X → R) (infer : R → X → Prop)
    (mesh : ∀ o x, infer o x → r x = o)
    {x y : X} (same : r x = r y) (diff : x ≠ y) :
    ¬ ∀ z, ∃ o, ∀ w, infer o w ↔ w = z := by
  intro exactAll
  obtain ⟨a,h⟩ := exactAll x
  obtain ⟨b,k⟩ := exactAll y
  have e := (mesh a x ((h x).mpr rfl)).symm.trans
    (same.trans (mesh b y ((k y).mpr rfl)))
  subst b
  exact diff ((k x).mp ((h x).mpr rfl))

structure Model (X R A : Type) where
  report : X → R
  update : X → A → X
  allowed : X → A → Prop
  better : X → X → Prop

variable (m : Model X R A)

/-- The model supplies the preference. Strictness matters for the horizon bound. -/
def Gain (x : X) (a : A) := m.allowed x a ∧ m.better (m.update x a) x

def Knows (x : X) (a : A) := WholeFiber m.report (fun y => Gain m y a) (m.report x)

theorem factive {x : X} {a : A} (h : Knows m x a) : Gain m x a :=
  whole_fiber_sound _ _ x h

theorem maximal (check : R → A → Prop)
    (sound : ∀ x a, check (m.report x) a → Gain m x a) (x : X) (a : A) :
    check (m.report x) a → Knows m x a :=
  whole_fiber_maximal m.report (fun y => Gain m y a) (fun o => check o a)
    (fun y => sound y a) (m.report x)

theorem knows_iff_no_obstruction (x : X) (a : A)
    (test : X → Bool) (correct : ∀ y, test y = true ↔ Gain m y a) :
    Knows m x a ↔ Gain m x a ∧ ∀ y, ¬ Obstruction.O m.report test x y := by
  constructor
  · intro h
    exact ⟨factive m h,fun y e => e.2 (((correct x).mpr (factive m h)).trans
      ((correct y).mpr (h y e.1.symm)).symm)⟩
  · rintro ⟨g,h⟩ y e
    apply (correct y).mp
    cases t : test y with
    | true => rfl
    | false => exact (h y ⟨e.symm,fun k => Bool.noConfusion
        (((correct x).mpr g).symm.trans (k.trans t))⟩).elim

/-- Only realized records need an action, even when X and A are empty. -/
abbrev Seen (r : X → R) := {o : R // ∃ x, r x = o}
def observe (x : X) : Seen m.report := ⟨m.report x,x,rfl⟩
abbrev Policy := Seen m.report → A

theorem policy_iff (π : Policy m) :
    (∀ x, Gain m x (π (observe m x))) ↔ ∀ x, Knows m x (π (observe m x)) := by
  refine ⟨fun h x y e => ?_, fun h x => factive m (h x)⟩
  have eq : observe m y = observe m x := Subtype.ext e
  rw [← eq]
  exact h y

theorem enough_iff :
    (∃ π : Policy m, ∀ x, Gain m x (π (observe m x))) ↔
    ∀ x, ∃ a, Knows m x a := by
  constructor
  · rintro ⟨π,h⟩ x
    exact ⟨_,(policy_iff m π).mp h x⟩
  · intro h
    have common (o : Seen m.report) : ∃ a, WholeFiber m.report (fun y => Gain m y a) o.val := by
      obtain ⟨x,e⟩ := o.property
      rw [← e]
      exact h x
    exact ⟨fun o => Classical.choose (common o),
      fun x => Classical.choose_spec (common (observe m x)) x rfl⟩

/-- A finite menu with a verified whole-fiber test supplies an executable selector. -/
def select (menu : List A) (check : R → A → Bool) (o : R) :=
  menu.find? (check o)

theorem select_iff (menu : List A) (check : R → A → Bool)
    (exactTest : ∀ x a, check (m.report x) a = true ↔ Knows m x a) (x : X) :
    (∃ a, select menu check (m.report x) = some a ∧ Knows m x a) ↔
      ∃ a ∈ menu, Knows m x a := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨a,List.mem_of_find?_eq_some h,g⟩
  · rintro ⟨a,ha,g⟩
    cases e : menu.find? (check (m.report x)) with
    | none => exact (List.find?_eq_none.mp e a ha ((exactTest x a).mpr g)).elim
    | some b => exact ⟨b,e,(exactTest x b).mp (List.find?_some e)⟩

def next (π : Policy m) (x : X) := m.update x (π (observe m x))
def run (π : Policy m) (x : X) : Nat → X
  | 0 => x
  | n+1 => next m π (run π x n)

def Sustains (start : X → Prop) (π : Policy m) :=
  ∀ x, start x → ∀ n, Gain m (run m π x n) (π (observe m (run m π x n)))

/-- One stationary policy for every permitted start. The invariant need not
be observable. Knowledge is relative to the states in the invariant. -/
theorem recursive_iff (start : X → Prop) :
    (∃ π, Sustains m start π) ↔
    ∃ I : X → Prop, (∀ x, start x → I x) ∧
      ∀ o : Seen m.report, ∃ a, ∀ y, I y → m.report y = o.val →
        Gain m y a ∧ I (m.update y a) := by
  constructor
  · rintro ⟨π,h⟩
    refine ⟨fun y => ∃ x, start x ∧ ∃ n, run m π x n = y,
      fun x s => ⟨x,s,0,rfl⟩,fun o => ⟨π o,?_⟩⟩
    rintro y ⟨x,s,n,rfl⟩ e
    have eq : observe m (run m π x n) = o := Subtype.ext e
    rw [← eq]
    exact ⟨h x s n,x,s,n+1,rfl⟩
  · rintro ⟨I,init,step⟩
    let π : Policy m := fun o => Classical.choose (step o)
    have good (y) (hy : I y) : Gain m y (π (observe m y)) ∧ I (next m π y) :=
      Classical.choose_spec (step (observe m y)) y hy rfl
    refine ⟨π,fun x s n => ?_⟩
    apply (good _ ?_).1
    induction n with
    | zero => exact init x s
    | succ n ih => exact (good _ ih).2

/-- ANA-006 §5. Only successful steps must project to the acyclic relation. -/
theorem finite_bound (π : Policy m) (x : X) (n : Nat)
    (progress : ∀ i, i < n → Gain m (run m π x i) (π (observe m (run m π x i))))
    (edge : R → R → Prop) (acyclic : Acyclic edge)
    (grounded : ∀ y a, Gain m y a → edge (m.report y) (m.report (m.update y a)))
    (carrier : List R) (cover : ∀ y, m.report y ∈ carrier) :
    n + 1 ≤ carrier.length := by
  let f := fun i => m.report (run m π x i)
  have chain (k d : Nat) (h : k + d ≤ n) :
      Chain edge (f k) ((List.range' (k+1) d).map f) := by
    induction d generalizing k with
    | zero => trivial
    | succ d ih => exact ⟨grounded _ _ (progress k (by omega)),ih (k+1) (by omega)⟩
  have nd := acyclic_chain_distinct edge acyclic (f 0) _ (chain 0 n (by omega))
  have sub : f 0 :: (List.range' 1 n).map f ⊆ carrier := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact cover _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact cover _
  simpa using List.Nodup.length_le_of_subset nd sub

/-- Exact finite whole-fiber test, given coverage and a correct gain test. -/
def scan [DecidableEq R] (states : List X) (test : X → A → Bool) (o : R) (a : A) :=
  states.all fun y => if m.report y = o then test y a else true

theorem scan_exact [DecidableEq R] (states : List X) (cover : ∀ y, y ∈ states)
    (test : X → A → Bool) (correct : ∀ y a, test y a = true ↔ Gain m y a)
    (x : X) (a : A) : scan m states test (m.report x) a = true ↔ Knows m x a := by
  unfold scan
  rw [List.all_eq_true]
  constructor
  · intro h y e
    apply (correct y a).mp
    simpa only [e,if_true] using h y (cover y)
  · intro h y _
    split
    · rename_i e
      exact (correct y a).mpr (h y e)
    · rfl

/-- Pairwise common updates do not suffice. Each hidden state forbids its own index. -/
theorem triple :
    (∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j) ∧
    ¬ ∃ a : Fin 3, ∀ i : Fin 3, a ≠ i :=
  ⟨by decide,fun ⟨a,h⟩ => h a rfl⟩

def watchers (lam : Nat) (a : Fin 3) := otherSum a (single a lam)

theorem blind (u v : Nat) : watchers u = watchers v :=
  funext fun a => ((three_patch_nat u).1 a).trans ((three_patch_nat v).1 a).symm

/-- Supplied calibration task on PO-000 §7.4. The first coordinate is a
revision counter. A revision succeeds only within tolerance of the raw defect. -/
def calibrate (ε : Nat) (r : Nat → R) :
    Model (Nat × Nat) R Nat where
  report x := r x.2
  allowed _ _ := True
  update x a := if rawScaled x.2 ≤ a + ε ∧ a ≤ rawScaled x.2 + ε
    then (x.1+1,x.2) else x
  better y x := x.1 < y.1

theorem calibrated (ε : Nat) (r : Nat → R) (x : Nat × Nat) (a : Nat) :
    Gain (calibrate ε r) x a ↔ rawScaled x.2 ≤ a + ε ∧ a ≤ rawScaled x.2 + ε := by
  simp only [Gain,calibrate,true_and]
  split
  · rename_i ok
    exact ⟨fun _ => ok,fun _ => Nat.lt_succ_self _⟩
  · rename_i fail
    exact ⟨fun e => (Nat.lt_irrefl _ e).elim,fun e => (fail e).elim⟩

theorem pointwise (ε : Nat) (x : Nat × Nat) :
    ∃ a, Gain (calibrate ε watchers) x a :=
  ⟨rawScaled x.2,(calibrated _ _ _ _).mpr ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

theorem no_known_calibration (ε : Nat) (x : Nat × Nat) :
    ¬ ∃ a, Knows (calibrate ε watchers) x a := by
  rintro ⟨a,h⟩
  obtain ⟨lam,_,tooLarge⟩ := no_nat_recovery_modulus (a+ε)
  exact Nat.not_le_of_lt tooLarge
    ((calibrated ε watchers (x.1,lam) a).mp (h (x.1,lam) (blind lam x.2))).1

theorem projection_blocks_policy (ε : Nat) :
    ¬ ∃ π : Policy (calibrate ε watchers), ∀ x,
      Gain (calibrate ε watchers) x (π (observe (calibrate ε watchers) x)) :=
  fun ⟨π,h⟩ => no_known_calibration ε (0,0) ⟨_,(policy_iff _ π).mp h (0,0)⟩

def augmented (lam : Nat) (_ : Fin 3) := rawScaled lam

theorem hidden_progress (ε : Nat) :
    (∀ n k : Nat, (calibrate ε augmented).report (n,k) =
      (calibrate ε augmented).report (n+1,k)) ∧
    ∃ π, Sustains (calibrate ε augmented) (fun _ => True) π := by
  let m := calibrate ε augmented
  let π : Policy m := fun o => o.val 0
  have h (x) : Gain m x (π (observe m x)) :=
    (calibrated ε augmented x (rawScaled x.2)).mpr
      ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  exact ⟨fun _ _ => rfl,π,fun x _ n => h (run m π x n)⟩

/-- Least realized natural value. -/
private theorem minimum (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ P j
    · obtain ⟨j,lt,p⟩ := e
      exact ih j lt p
    · exact ⟨n,h,fun j p => Nat.le_of_not_lt fun lt => e ⟨j,lt,p⟩⟩

/-- Exact threshold for every observation of the three-patch scale.
The selected action can be reused forever because scale is unchanged. -/
theorem calibration_iff (ε : Nat) (r : Nat → R) :
    (∃ π, Sustains (calibrate ε r) (fun _ => True) π) ↔
    ∀ u v, r u = r v → rawScaled u ≤ rawScaled v + 2*ε := by
  let m := calibrate ε r
  constructor
  · rintro ⟨π,h⟩ u v e
    have start (w : Nat) : Gain m (0,w) (π (observe m (0,w))) := h (0,w) trivial 0
    have a := (calibrated ε r (0,u) _).mp (start u)
    have b := (calibrated ε r (0,v) _).mp (start v)
    have eq : observe m (0,u) = observe m (0,v) := Subtype.ext e
    rw [eq] at a
    dsimp only at a b
    omega
  · intro diam
    have localGain (x : Nat × Nat) : ∃ a, Knows m x a := by
      let P := fun k => ∃ u, r u = r x.2 ∧ rawScaled u = k
      obtain ⟨k,⟨u,e,eq⟩,lo⟩ := minimum P (rawScaled x.2) ⟨x.2,rfl,rfl⟩
      refine ⟨k+ε,fun y same => (calibrated ε r y _).mpr ?_⟩
      change r y.2 = r x.2 at same
      have lower := lo _ ⟨y.2,same,rfl⟩
      have upper := diam y.2 u (same.trans e.symm)
      omega
    obtain ⟨π,h⟩ := (enough_iff m).mpr localGain
    exact ⟨π,fun x _ n => h (run m π x n)⟩

theorem breuer_with_progress (ε : Nat)
    (infer : (Fin 3 → Nat) → Nat × Nat → Prop)
    (mesh : ∀ o x, infer o x → augmented x.2 = o) :
    (¬ ∀ z, ∃ o, ∀ w, infer o w ↔ w = z) ∧
    ∃ π, Sustains (calibrate ε augmented) (fun _ => True) π :=
  ⟨breuer (fun x : Nat × Nat => augmented x.2) infer mesh
    (x := (0,0)) (y := (1,0)) rfl (by decide), (hidden_progress ε).2⟩

theorem no_sustained_finite (start : X → Prop) (x : X) (hx : start x)
    (edge : R → R → Prop) (acyclic : Acyclic edge)
    (grounded : ∀ y a, Gain m y a → edge (m.report y) (m.report (m.update y a)))
    (carrier : List R) (cover : ∀ y, m.report y ∈ carrier) :
    ¬ ∃ π, Sustains m start π := by
  rintro ⟨π,h⟩
  exact Nat.not_succ_le_self _ (finite_bound m π x carrier.length
    (fun i _ => h x hx i) edge acyclic grounded carrier cover)

private theorem failed_test (p : X → Bool) (xs : List X) (h : xs.all p ≠ true) :
    ∃ x, x ∈ xs ∧ p x ≠ true := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases e : p x with
    | false => exact ⟨x,List.mem_cons_self,by rw [e]; decide⟩
    | true =>
      obtain ⟨y,memb,f⟩ := ih (fun g => h (by simp [e,g]))
      exact ⟨y,List.mem_cons_of_mem _ memb,f⟩

/-- Finite synthesis without choice. A refusal is exact for the supplied menu. -/
theorem finite_synthesis [DecidableEq R] (states : List X) (cover : ∀ y, y ∈ states)
    (menu : List A) (test : X → A → Bool) (correct : ∀ y a, test y a = true ↔ Gain m y a)
    (x : X) :
    select menu (scan m states test) (m.report x) = none ↔
    ∀ a ∈ menu, ∃ y, m.report y = m.report x ∧ ¬ Gain m y a := by
  unfold select scan
  rw [List.find?_eq_none]
  constructor
  · intro h a ha
    obtain ⟨y,_,fail⟩ := failed_test _ _ (h a ha)
    split at fail
    · rename_i eq
      exact ⟨y,eq,fun g => fail ((correct y a).mpr g)⟩
    · exact (fail rfl).elim
  · intro h a ha ok
    obtain ⟨y,e,g⟩ := h a ha
    have t := List.all_eq_true.mp ok y (cover y)
    exact g ((correct y a).mp (by simpa only [e,if_true] using t))

#print axioms failed_test
#print axioms minimum
#print axioms breuer
#print axioms factive
#print axioms maximal
#print axioms knows_iff_no_obstruction
#print axioms policy_iff
#print axioms enough_iff
#print axioms select_iff
#print axioms recursive_iff
#print axioms finite_bound
#print axioms scan_exact
#print axioms triple
#print axioms blind
#print axioms calibrated
#print axioms pointwise
#print axioms no_known_calibration
#print axioms projection_blocks_policy
#print axioms hidden_progress
#print axioms calibration_iff
#print axioms breuer_with_progress
#print axioms no_sustained_finite
#print axioms finite_synthesis
end Aleph.EmbeddedImprovement
