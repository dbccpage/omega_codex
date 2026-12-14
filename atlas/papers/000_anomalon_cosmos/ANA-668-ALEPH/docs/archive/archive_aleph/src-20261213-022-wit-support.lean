import Init
namespace Erasure
variable {X R : Type}
structure Rules (X R : Type) where
  arity : R → Nat
  premise : (r : R) → Fin (arity r) → X
  output : R → X
inductive Tree (F : Rules X R) : X → Type
  | leaf (x) : Tree F x
  | node (r : R) (sub : ∀ i, Tree F (F.premise r i)) : Tree F (F.output r)
variable {F : Rules X R} {x : X}
def used : {x : X} → Tree F x → List (Sum X R)
  | _, .leaf a => [.inl a]
  | _, .node r sub => .inr r :: (List.finRange (F.arity r)).flatMap (fun i => used (sub i))
abbrev Live (A : Sum X R → Prop) (t : Tree F x) := ∀ z ∈ used t, A z
inductive Cl (F : Rules X R) (A : Sum X R → Prop) : X → Prop
  | base (x : X) : A (.inl x) → Cl F A x
  | fire (r : R) : A (.inr r) → (∀ i, Cl F A (F.premise r i)) → Cl F A (F.output r)
variable {A : Sum X R → Prop}
theorem sound (t : Tree F x) (v : Live A t) : Cl F A x := by
  induction t with
  | leaf a => exact .base a (v _ (by simp [used]))
  | node r sub ih =>
    apply Cl.fire r (v _ (by simp [used]))
    intro i
    apply ih i
    intro z hz
    apply v
    rw [used]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hz⟩)
theorem collect {n : Nat} {B : Fin n → Type} (P : (i : Fin n) → B i → Prop)
    (h : ∀ i, ∃ b, P i b) : ∃ g : ∀ i, B i, ∀ i, P i (g i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := h 0
    obtain ⟨g,hg⟩ := ih (B := fun i => B i.succ) (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases b g, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hb
    | succ i => exact hg i
theorem complete (h : Cl F A x) : ∃ t : Tree F x, Live A t := by
  induction h with
  | base x hx =>
    refine ⟨.leaf x, ?_⟩
    simpa [Live,used]
  | fire r hr _ ih =>
    obtain ⟨sub,ok⟩ := collect (B := fun i => Tree F (F.premise r i)) (fun _ t => Live A t) ih
    refine ⟨.node r sub, ?_⟩
    intro z hz
    rw [used] at hz
    rcases List.mem_cons.mp hz with e | h
    · exact e.symm ▸ hr
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      exact ok i z hi
def Model (F : Rules X R) (A : Sum X R → Prop) (P : X → Prop) :=
  (∀ x, A (.inl x) → P x) ∧
  (∀ r, A (.inr r) → (∀ i, P (F.premise r i)) → P (F.output r))
theorem least {P : X → Prop} (m : Model F A P) (h : Cl F A x) : P x := by
  induction h with
  | base a h => exact m.1 a h
  | fire r hr _ ih => exact m.2 r hr ih
def Safe (P N : X → Prop) := ∀ x, N x → ¬ P x
theorem completion (F : Rules X R) (A : Sum X R → Prop) (N : X → Prop) :
    (∃ P, Model F A P ∧ Safe P N) ↔ Safe (Cl F A) N :=
  ⟨fun ⟨_,m,h⟩ y ny cy => h y ny (least m cy),
   fun h => ⟨Cl F A,⟨Cl.base,Cl.fire⟩,h⟩⟩
theorem greatestNegative (P N : X → Prop) :
    Safe P (fun y => N y ∧ ¬ P y) ∧
    ∀ M : X → Prop, (∀ y, M y → N y) → Safe P M → ∀ y, M y → N y ∧ ¬ P y :=
  ⟨fun _ h => h.2, fun _ sub safe y hy => ⟨sub y hy,safe y hy⟩⟩
theorem survives {Y : Type} (i : X → Y) {N : X → Prop} {Q M : Y → Prop}
    (m : Model F A (fun y => Q (i y))) (neg : ∀ y, N y → M (i y))
    (pos : Cl F A x) (bad : N x) : ¬ Safe Q M :=
  fun h => h _ (neg _ bad) (least (P := fun y => Q (i y)) m pos)
def cut (A : Sum X R → Prop) (W : Sum X R → Bool) (z : Sum X R) := A z ∧ W z = false
theorem replay (W : Sum X R → Bool) :
    Cl F (cut A W) x ↔ ∃ t : Tree F x, Live A t ∧ (used t).any W = false := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := complete h
    exact ⟨t,fun z hz => (ht z hz).1,List.any_eq_false.mpr
      (fun z hz e => Bool.false_ne_true ((ht z hz).2.symm.trans e))⟩
  · rintro ⟨t,ht,untouched⟩
    apply sound t
    intro z hz
    exact ⟨ht z hz, Bool.eq_false_iff.mpr ((List.any_eq_false.mp untouched) z hz)⟩
def Hits (F : Rules X R) (A : Sum X R → Prop) (N : X → Prop) (W : Sum X R → Bool) :=
  ∀ y, N y → ∀ t : Tree F y, Live A t → ∃ z ∈ used t, W z = true
theorem hitting (N : X → Prop) (W : Sum X R → Bool) :
    Safe (Cl F (cut A W)) N ↔ Hits F A N W := by
  constructor
  · intro ok y ny t ht
    apply List.any_eq_true.mp
    cases h : (used t).any W with
    | true => rfl
    | false => exact False.elim (ok y ny ((replay W).mpr ⟨t,ht,h⟩))
  · intro hits y ny cy
    obtain ⟨t,ht,free⟩ := (replay W).mp cy
    exact Bool.false_ne_true (free.symm.trans (List.any_eq_true.mpr (hits y ny t ht)))
theorem lawful (N K : X → Prop) (W : Sum X R → Bool) :
    (Safe (Cl F (cut A W)) N ∧ (∀ y, K y → Cl F (cut A W) y)) ↔
    (Hits F A N W ∧ ∀ y, K y → ∃ t : Tree F y, Live A t ∧ (used t).any W = false) :=
  ⟨fun h => ⟨(hitting N W).mp h.1,fun y k => (replay W).mp (h.2 y k)⟩,
   fun h => ⟨(hitting N W).mpr h.1,fun y k => (replay W).mpr (h.2 y k)⟩⟩
abbrev Sub {T : Type} (U V : T → Prop) := ∀ t, U t → V t
theorem mono {B : Sum X R → Prop} (inc : Sub A B) : Sub (Cl F A) (Cl F B) :=
  fun _ h => least ⟨fun y a => Cl.base y (inc _ a),
    fun r a => Cl.fire r (inc _ a)⟩ h
theorem mandatory (F : Rules X R) (A D : Sum X R → Prop) (N : X → Prop)
    (da : Sub D A) :
    (∃ B, Sub D B ∧ Sub B A ∧ Safe (Cl F B) N) ↔ Safe (Cl F D) N :=
  ⟨fun ⟨_,db,_,ok⟩ y ny cy => ok y ny (mono db y cy),
   fun ok => ⟨D,fun _ => id,da,ok⟩⟩
def loop : Rules Unit Unit := ⟨fun _ => 1,fun _ _ => (),fun _ => ()⟩
def onlyRule : Sum Unit Unit → Prop
  | .inl _ => False
  | .inr _ => True
theorem cycle : ¬ Cl loop onlyRule () :=
  fun h => least (P := fun _ => False) ⟨fun _ a => a, fun _ _ hs => hs ⟨0, Nat.zero_lt_succ 0⟩⟩ h
def chain : Nat → Tree loop ()
  | 0 => .leaf ()
  | n+1 => .node () (fun _ => chain n)
theorem unboundedTrees (n : Nat) : (used (chain n)).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Sum.inr () :: ([0] : List (Fin 1)).flatMap
      (fun _ => used (chain n))).length = n+1+1
    simp [ih]
theorem identified {Y : Type} {a b : X} (q : X → Y) (T : Y → Y → Prop)
    (kept : T (q a) (q b)) (ir : ∀ y, ¬ T y y) : q a ≠ q b :=
  fun h => ir _ (h.symm ▸ kept : T (q a) (q a))
theorem outside {Y : Type} (i : X → Y) (P : X → Prop) (Q : Y → Prop)
    (noneOld : ∀ a, ¬ P a) (reflects : ∀ a, Q (i a) → P a)
    (y : Y) (h : Q y) : ∀ a, i a ≠ y :=
  fun a eq => noneOld a (reflects a (eq.symm ▸ h))
theorem coreTest (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop) :
    (∃ B, Sub D B ∧ Sub B A ∧ Safe (Cl F B) N ∧ Sub K (Cl F B)) ↔
    (Sub D A ∧ ∃ S, Sub S A ∧ Sub K (Cl F S) ∧
      Safe (Cl F (fun z => D z ∨ S z)) N) := by
  constructor
  · rintro ⟨B,db,ba,safe,keep⟩
    refine ⟨fun z h => ba z (db z h), B,ba,keep,?_⟩
    exact fun y ny cy => safe y ny (mono (B := B) (fun z h => h.elim (db z) id) y cy)
  · rintro ⟨da,S,sa,keep,safe⟩
    refine ⟨fun z => D z ∨ S z,fun _ h => .inl h,
      fun z h => h.elim (da z) (sa z),safe,?_⟩
    exact fun y k => mono (A := S) (fun _ h => .inr h) y (keep y k)
def trim (F : Rules X R) (B D : Sum X R → Prop) (K : X → Prop) (z : Sum X R) :=
  D z ∨ ∃ y, K y ∧ ∃ t : Tree F y, Live B t ∧ z ∈ used t
theorem trimSafe (D : Sum X R → Prop) (N K : X → Prop) (db : Sub D A)
    (ok : Safe (Cl F A) N) (keep : Sub K (Cl F A)) :
    Sub (trim F A D K) A ∧ Safe (Cl F (trim F A D K)) N ∧
      Sub K (Cl F (trim F A D K)) := by
  have sub : Sub (trim F A D K) A := by
    rintro z (d | ⟨_,_,_,live,hz⟩)
    · exact db z d
    · exact live z hz
  refine ⟨sub,fun y ny cy => ok y ny (mono sub y cy),?_⟩
  intro y ky
  obtain ⟨t,ht⟩ := complete (keep y ky)
  exact sound t (fun z hz => Or.inr ⟨y,ky,t,ht,hz⟩)
end Erasure
