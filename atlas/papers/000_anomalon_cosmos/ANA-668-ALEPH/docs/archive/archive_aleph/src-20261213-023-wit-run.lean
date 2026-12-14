import WolandErasure.Prices
namespace Erasure.Run
open Prices
structure State where
  gone : Mask
  extra : Bool
  recorded : Bool
structure Policy where
  pinA : Bool
  pinB : Bool
inductive Goal where | safe | partner | record
inductive Move where | erase (w : Mask) | extend | publish deriving DecidableEq
open Goal Move
def execute (s : State) : Move → State
  | erase w => {s with gone := w}
  | extend => {s with extra := true}
  | publish => {s with recorded := true}
def enabled (s : State) : Move → Bool
  | erase w => subset s.gone w && w != s.gone
  | extend => !s.extra
  | publish => !s.gone.1 && !s.recorded
def goal (s : State) : Goal → Bool
  | safe => clean s.gone
  | partner => s.gone.1 || !s.gone.2.1 || !s.gone.2.2 || s.extra
  | record => s.recorded && !s.gone.1
def keep (p : Policy) (s t : State) : Bool :=
  (!p.pinA || !t.gone.1) && (!p.pinB || !t.gone.2.1) &&
  (!s.recorded || goal t record) && (!goal s safe || goal t safe)
def machine (p : Policy) : Machine State Goal Move where
  run := execute
  enabled s m := enabled s m = true
  retain s t := keep p s t = true
  goal g s := goal s g = true
def ok (p : Policy) (s : State) (g : Goal) (m : Move) :=
  !goal s g && enabled s m && keep p s (execute s m) && goal (execute s m) g
theorem certified (p : Policy) (s : State) (g : Goal) (m : Move) :
    ok p s g m = true ↔ Step (machine p) s (execute s m) g m := by
  simp only [ok,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨bad,en⟩,k⟩,good⟩
    exact ⟨Bool.eq_false_iff.mp bad,en,rfl,k,good⟩
  · intro h
    exact ⟨⟨⟨Bool.eq_false_iff.mpr h.blocked,h.permitted⟩,h.retained⟩,h.solved⟩
def internal := (masks.map erase) ++ [publish]
def menu := extend :: internal
theorem covers (m : Move) : m ∈ menu := by
  cases m with
  | erase w => simp [menu,internal,exhaustive w]
  | extend => simp [menu]
  | publish => simp [menu,internal]
def work (s : State) : Move → Nat
  | erase w => size w - size s.gone
  | extend => 1
  | publish => 0
def choose (p : Policy) (s : State) (g : Goal) :=
  best (ok p s g) (work s) menu
theorem choiceSound {p : Policy} {s : State} {g : Goal} {m : Move}
    (h : choose p s g = some m) :
    Step (machine p) s (execute s m) g m ∧
    ∀ n, Step (machine p) s (execute s n) g n → work s m ≤ work s n := by
  have spec := optimal (ok p s g) (work s) menu
  unfold choose at h
  rw [h] at spec
  exact ⟨(certified _ _ _ _).mp spec.2.1,
    fun n hn => spec.2.2 n (covers n) ((certified _ _ _ _).mpr hn)⟩
theorem noStep {p : Policy} {s : State} {g : Goal}
    (h : choose p s g = none) (m : Move) (t : State) : ¬ Step (machine p) s t g m := by
  intro st
  have eq : t = execute s m := st.result
  subst t
  exact refused (price := work s) covers h m ((certified _ _ _ _).mpr st)
def holdA : Policy := ⟨true,false⟩
def holdBoth : Policy := ⟨true,true⟩
def loose : Policy := ⟨false,false⟩
def s0 : State := ⟨free,false,false⟩
def s1 := execute s0 publish
def s2 := execute s1 (erase bc)
def s3 := execute s2 extend
def bare : State := ⟨bc,false,false⟩
theorem trace :
    History (machine holdA) s0 [(record,publish),(safe,erase bc),(partner,extend)] s3 := by
  have h0 : choose holdA s0 record = some publish := by decide
  have h1 : choose holdA s1 safe = some (erase bc) := by decide
  have h2 : choose holdA s2 partner = some extend := by decide
  exact .next (choiceSound h0).1 (.next (choiceSound h1).1 (.next (choiceSound h2).1 (.stop _)))
theorem audit :
    goal s1 partner = true ∧ goal s2 partner = false ∧
    goal s3 partner = true ∧ goal s3 safe = true ∧ goal s3 record = true ∧
    ok holdA s1 safe extend = false ∧
    best (ok holdA s2 partner) (work s2) internal = none ∧
    ok loose bare partner (erase (true,true,true)) = true ∧
    ok loose bare partner extend = true ∧
    goal s1 safe = false ∧ choose holdBoth s1 safe = none ∧
    choose holdA s3 safe = none ∧ choose holdA s3 partner = none ∧
    choose holdA s3 record = none := by
  repeat' apply And.intro
  all_goals decide
theorem terminal (m : Move) (t : State) (g : Goal) :
    ¬ Step (machine holdBoth) s1 t g m := by
  cases g <;> apply noStep <;> decide
theorem requiredGrowth {t : State} {m : Move} (h : Step (machine holdA) s2 t partner m) :
    m = extend ∧ work s2 m = 1 := by
  have eq : t = execute s2 m := h.result
  subst t
  have good := (certified _ _ _ _).mpr h
  have blocked : best (ok holdA s2 partner) (work s2) internal = none := by decide
  have spec := optimal (ok holdA s2 partner) (work s2) internal
  rw [blocked] at spec
  rcases List.mem_cons.mp (covers m) with e | mem
  · exact ⟨e,by rw [e]; rfl⟩
  · exact False.elim (spec m mem good)
def firstInternal (p : Policy) (s : State) (g : Goal) : Option Move :=
  match best (ok p s g) (work s) internal with
  | some m => some m
  | none => choose p s g
theorem discipline (p : Policy) (s : State) (g : Goal) :
    (firstInternal p s g = some extend →
      ∀ m ∈ internal, ¬ Step (machine p) s (execute s m) g m) ∧
    (∀ m, firstInternal p s g = some m → Step (machine p) s (execute s m) g m) := by
  have spec := optimal (ok p s g) (work s) internal
  unfold firstInternal
  cases e : best (ok p s g) (work s) internal with
  | none =>
    rw [e] at spec
    exact ⟨fun _ m mem h => spec m mem ((certified _ _ _ _).mpr h),
      fun _ h => (choiceSound h).1⟩
  | some b =>
    rw [e] at spec
    constructor
    · intro eq
      have be : b = extend := Option.some.inj eq
      have mem : b ∈ internal := spec.1
      rw [be] at mem
      simp [internal] at mem
    · intro m eq
      have be : b = m := Option.some.inj eq
      subst m
      exact (certified _ _ _ _).mp spec.2.1
theorem tie :
    choose loose bare partner = some extend ∧
    firstInternal loose bare partner = some (erase (true,true,true)) ∧
    work bare extend = work bare (erase (true,true,true)) := by decide
theorem safetyMeaning (s : State) :
    goal s safe = true ↔ ¬ Cl sys (stock s.gone (fun _ => true)) Atom.X :=
  (link s.gone).symm
theorem twoOrders :
    execute (execute s0 publish) (erase bc) = execute (execute s0 (erase bc)) publish ∧
    History (machine holdA) s0 [(safe,erase bc),(record,publish),(partner,extend)] s3 :=
  ⟨rfl,.next ((certified _ _ _ _).mp (by decide))
    (.next ((certified _ _ _ _).mp (by decide))
      (.next ((certified _ _ _ _).mp (by decide)) (.stop _)))⟩
end Erasure.Run
