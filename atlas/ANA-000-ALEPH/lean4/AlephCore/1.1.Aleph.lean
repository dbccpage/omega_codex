import Init
import Std.Data.HashMap
import AlephCore.«1.0.Core»

set_option autoImplicit false

/-! ============================================================================
    LAYER II : `Aleph` — THE LEAN 4 DEVELOPMENT SYSTEM
============================================================================

Terms (host, priced): downstream of `AlephCore.«1.0.Core»`, not a bottom.
Imports `Std.Data.HashMap`; `Algebra.transport` uses `funext`/`propext`
and the support-repair arguments use `Classical.byContradiction`
(compiled census for `transport` at end of file). Finite constructive
results in this file do not inherit, and are not promoted by, those
classical terms.
-/

namespace Aleph

/-! ## 1. `Aleph.Dynamics` — Myhill-Nerode Future Equivalence & Closure -/

namespace Dynamics
section
variable {X Y A O : Type}

def run (step : X → A → X) (x : X) (w : List A) : X := w.foldl step x

def Future (step : X → A → X) (q : X → O) (x y : X) : Prop :=
  ∀ w, q (run step x w) = q (run step y w)

theorem largest (step : X → A → X) (q : X → O) (R : X → X → Prop)
    (out : ∀ x y, R x y → q x = q y)
    (stable : ∀ x y, R x y → ∀ a, R (step x a) (step y a)) :
    ∀ x y, R x y → Future step q x y := by
  intro x y h w
  induction w generalizing x y with
  | nil => exact out x y h
  | cons a w ih => exact ih _ _ (stable x y h a)

theorem stableFuture (step : X → A → X) (q : X → O) (x y : X)
    (h : Future step q x y) (a : A) : Future step q (step x a) (step y a) :=
  fun w => h (a :: w)

theorem criterion (step : X → A → X) (p : X → Y) :
    (∀ x y, p x = p y → Future step p x y) ↔
    ∀ x y, p x = p y → ∀ a, p (step x a) = p (step y a) :=
  ⟨fun h x y e a => h x y e [a],
   largest step p (fun x y => p x = p y) (fun _ _ e => e)⟩

theorem mergeFeasible (step : X → A → X) (q : X → O) (M : X → X → Prop) :
    (∃ R : X → X → Prop, Equivalence R ∧ (∀ x y, M x y → R x y) ∧
      (∀ x y, R x y → q x = q y) ∧
      (∀ x y, R x y → ∀ a, R (step x a) (step y a))) ↔
    ∀ x y, M x y → Future step q x y := by
  constructor
  · rintro ⟨R, _, m, o, s⟩ x y e; exact largest step q R o s x y (m x y e)
  · intro h
    exact ⟨Future step q,
      ⟨fun _ _ => rfl, fun g w => (g w).symm, fun g k w => (g w).trans (k w)⟩,
      h, fun _ _ e => e [], stableFuture step q⟩

def Same (D : A → X → O) (s : List A) (x y : X) : Prop :=
  ∀ a, a ∈ s → D a x = D a y

def Recovers (D : A → X → O) (s : List A) (a : A) : Prop :=
  ∀ x y, Same D s x y → D a x = D a y

theorem adjoin (D : A → X → O) (s : List A) (a : A) :
    Recovers D s a ↔ ∀ x y, Same D s x y ↔ Same D (a :: s) x y := by
  constructor
  · intro h x y
    constructor
    · intro e b hb
      rcases List.mem_cons.mp hb with rfl | h'
      · exact h x y e
      · exact e _ h'
    · exact fun e b hb => e b (List.Mem.tail _ hb)
  · intro h x y e; exact (h x y).mp e a (List.Mem.head _)

theorem collapseCriterion (D : A → X → O) (build : List A → A → Prop)
    (law : ∀ s a, build s a ↔ ∀ b, build s b ↔ build (a :: s) b) :
    (∀ s t, (∀ x y, Same D s x y ↔ Same D t x y) ↔ (∀ b, build s b ↔ build t b)) ↔
    (∀ s a, Recovers D s a ↔ build s a) := by
  constructor
  · intro h s a; exact (adjoin D s a).trans ((h s (a :: s)).trans (law s a).symm)
  · intro h s t
    constructor
    · intro e a; rw [← h, ← h]
      exact ⟨fun g x y z => g x y ((e x y).mpr z), fun g x y z => g x y ((e x y).mp z)⟩
    · intro e x y
      have r : ∀ a, Recovers D s a ↔ Recovers D t a :=
        fun a => (h s a).trans ((e a).trans (h t a).symm)
      exact ⟨fun g a ha => (r a).mpr (fun _ _ z => z a ha) x y g,
             fun g a ha => (r a).mp (fun _ _ z => z a ha) x y g⟩

end
end Dynamics

/-! ## 2. `Aleph.Algebra` — Gadgets, Product Loss & Support Saturation Repair -/

namespace Algebra

def T (a b c : Bool) : Bool := (a ^^ b) == c

theorem wire (a b c d : Bool) :
    (∃ t, T a b t = true ∧ T c d t = true) ↔ (a ^^ b) = (c ^^ d) := by
  simp [T]; exact eq_comm

theorem splitWire (a b c d : Bool) :
    ∃ t u, T a b t = true ∧ T c d u = true := ⟨a ^^ b, c ^^ d, by simp [T]⟩

theorem equalityGadget : ∀ a b u v : Bool,
    (T a b u = true ∧ T a u v = true ∧ T b u v = true) ↔
    a = b ∧ u = false ∧ v = a := by decide

theorem zeroGadget : ∀ a x y z : Bool,
    (T a x y = true ∧ T a y z = true ∧ T a z x = true ∧ T x y z = true) ↔
    a = false ∧ x = false ∧ y = false ∧ z = false := by decide

theorem signedCycle : ∀ x y z : Bool,
    (∃ a b c : Bool, (a ^^ b) = x ∧ (b ^^ c) = y ∧ (c ^^ a) = z) ↔
    (x ^^ y ^^ z) = false := by decide

def dot (w x : Nat × Nat × Nat) : Nat := w.1 * x.1 + w.2.1 * x.2.1 + w.2.2 * x.2.2
def mul (w x : Nat × Nat × Nat) : Nat × Nat × Nat := (w.1 * x.1, w.2.1 * x.2.1, w.2.2 * x.2.2)

theorem productLoss :
    let u := (1, 1, 0); let v := (1, 0, 1); let x := (1, 0, 0); let y := (0, 1, 1)
    dot u x = dot u y ∧ dot v x = dot v y ∧ mul u v = x ∧
    dot (mul u v) x = 1 ∧ dot (mul u v) y = 0 := by decide

theorem doubleBasis (x y : Nat × Nat × Nat) :
    (dot (2, 0, 0) x = dot (2, 0, 0) y ∧ dot (0, 2, 0) x = dot (0, 2, 0) y ∧
     dot (0, 0, 2) x = dot (0, 0, 2) y) ↔ x = y := by
  simp [dot, Prod.ext_iff] <;> omega

theorem orStar (a b c d : Nat) (s : a + b = c + d) (t : a + 2 * b = c + 2 * d) :
    a = c ∧ b = d := by omega

theorem noEquivariant : ∀ a b c d : Bool,
    (a ^^ b ^^ c ^^ d) = true → ¬ (a = b ∧ b = c ∧ c = d ∧ d = a) := by decide

theorem tagFlip : ∀ s : Bool,
    (∀ x y : Bool, ((x ^^ y) ^^ s) = ((x ^^ s) ^^ (y ^^ s))) ↔ s = false := by decide

section SupportRepair
variable {J : Type}
abbrev V (J : Type) := J → Nat

inductive Gen (A : V J → Prop) : V J → Prop where
  | gen {v : V J} : A v → Gen A v
  | zero : Gen A (fun _ => 0)
  | one : Gen A (fun _ => 1)
  | add {x y : V J} : Gen A x → Gen A y → Gen A (fun i => x i + y i)
  | mul {x y : V J} : Gen A x → Gen A y → Gen A (fun i => x i * y i)

theorem substitute {A B : V J → Prop} (h : ∀ x, A x → Gen B x) {v : V J}
    (g : Gen A v) : Gen B v := by
  induction g with
  | gen a => exact h _ a
  | zero => exact .zero
  | one => exact .one
  | add _ _ u v => exact .add u v
  | mul _ _ u v => exact .mul u v

def cap (r a : Nat) : Nat := min (r + 1) a

theorem exactTarget (r a : Nat) : cap r a = r ↔ a = r := by unfold cap; omega
theorem capAdd (r a b : Nat) : cap r (cap r a + cap r b) = cap r (a + b) := by unfold cap; omega
theorem capOne (r : Nat) : cap r 1 = 1 := by unfold cap; omega

theorem capLeft (r a b : Nat) : cap r (cap r a * b) = cap r (a * b) := by
  cases b with
  | zero => simp [cap]
  | succ b =>
    by_cases h : a ≤ r + 1
    · have e : cap r a = a := by unfold cap; omega
      rw [e]
    · have e : cap r a = r + 1 := by unfold cap; omega
      rw [e, Nat.mul_succ, Nat.mul_succ]; unfold cap; omega

theorem capMul (r a b : Nat) : cap r (cap r a * cap r b) = cap r (a * b) := by
  rw [capLeft, Nat.mul_comm, capLeft, Nat.mul_comm]

inductive Sat (A : V J → Prop) (r : V J) : V J → Prop where
  | gen {v : V J} : A v → Sat A r (fun i => cap (r i) (v i))
  | zero : Sat A r (fun _ => 0)
  | one : Sat A r (fun _ => 1)
  | add {x y : V J} : Sat A r x → Sat A r y → Sat A r (fun i => cap (r i) (x i + y i))
  | mul {x y : V J} : Sat A r x → Sat A r y → Sat A r (fun i => cap (r i) (x i * y i))

theorem forward {A : V J → Prop} (r : V J) {v : V J} (g : Gen A v) :
    Sat A r (fun i => cap (r i) (v i)) := by
  induction g with
  | gen a => exact .gen a
  | zero => exact .zero
  | one => simp only [capOne]; exact .one
  | add _ _ u v => simpa only [capAdd] using Sat.add u v
  | mul _ _ u v => simpa only [capMul] using Sat.mul u v

theorem backward {A : V J → Prop} {r v : V J} (g : Sat A r v) :
    ∃ w, Gen A w ∧ ∀ i, cap (r i) (w i) = v i := by
  induction g with
  | gen a => exact ⟨_, .gen a, fun _ => rfl⟩
  | zero => exact ⟨_, .zero, fun _ => rfl⟩
  | one => exact ⟨_, .one, fun _ => capOne _⟩
  | add _ _ u v =>
    obtain ⟨x, hx, ex⟩ := u; obtain ⟨y, hy, ey⟩ := v
    exact ⟨_, .add hx hy, fun i => by simp only [← ex i, ← ey i, capAdd]⟩
  | mul _ _ u v =>
    obtain ⟨x, hx, ex⟩ := u; obtain ⟨y, hy, ey⟩ := v
    exact ⟨_, .mul hx hy, fun i => by simp only [← ex i, ← ey i, capMul]⟩

theorem saturation (A : V J → Prop) (r : V J) : Gen A r ↔ Sat A r r := by
  constructor
  · intro g
    have e : (fun i => cap (r i) (r i)) = r := funext fun _ => (exactTarget _ _).mpr rfl
    exact Eq.mp (congrArg (Sat A r) e) (forward r g)
  · intro g
    obtain ⟨w, h, e⟩ := backward g
    have eq : w = r := funext fun i => (exactTarget _ _).mp (e i)
    exact eq ▸ h

def Hit (w : V J) (f : J → Prop) : Prop := ∃ i, w i ≠ 0 ∧ f i
def Recover (A : V J → Prop) (r : V J) : Prop :=
  ∀ f g, (∀ w, A w → (Hit w f ↔ Hit w g)) → (Hit r f ↔ Hit r g)
def Covered (A : V J → Prop) (r : V J) : Prop :=
  ∀ i, r i ≠ 0 → ∃ w, A w ∧ w i ≠ 0 ∧ ∀ j, w j ≠ 0 → r j ≠ 0

theorem hitTransfer {A : V J → Prop} {r : V J} (c : Covered A r) {f g : J → Prop}
    (h : ∀ w, A w → Hit w f → Hit w g) : Hit r f → Hit r g := by
  rintro ⟨i, t, u⟩; obtain ⟨w, a, b, d⟩ := c i t; obtain ⟨j, k, l⟩ := h w a ⟨i, b, u⟩
  exact ⟨j, d j k, l⟩

theorem unionCriterion (A : V J → Prop) (r : V J) : Recover A r ↔ Covered A r := by
  classical
  constructor
  · intro recov i hi
    apply Classical.byContradiction; intro bad
    have e := recov (fun j => r j = 0) (fun j => r j = 0 ∨ j = i)
    have k : ∀ w, A w → (Hit w (fun j => r j = 0) ↔ Hit w (fun j => r j = 0 ∨ j = i)) := by
      intro w a
      constructor
      · rintro ⟨j, h, g⟩; exact ⟨j, h, .inl g⟩
      · rintro ⟨j, h, g | rfl⟩
        · exact ⟨j, h, g⟩
        · exact Classical.byContradiction fun u => bad ⟨w, a, h, fun j hj z => u ⟨j, hj, z⟩⟩
    obtain ⟨_, a, b⟩ := (e k).mpr ⟨i, hi, .inr rfl⟩; exact a b
  · intro c _ _ h
    exact ⟨hitTransfer c fun w a => (h w a).mp, hitTransfer c fun w a => (h w a).mpr⟩

theorem invisible {A : V J → Prop} {i j : J}
    (h : ∀ w, A w → w i = w j) {v : V J} (g : Gen A v) : v i = v j := by
  induction g with
  | gen a => exact h _ a
  | zero | one => rfl
  | add _ _ x y => simp only [x, y]
  | mul _ _ x y => simp only [x, y]

def EvenFamily (w : V J) : Prop := ∀ i, w i % 2 = 0

theorem parity {v : V J} (g : Gen EvenFamily v) (i j : J) : v i % 2 = v j % 2 := by
  induction g with
  | gen a => exact (a i).trans (a j).symm
  | zero | one => rfl
  | add _ _ x y =>
    exact (Nat.add_mod _ _ 2).trans
      ((congrArg (fun z => z % 2) (congr (congrArg Nat.add x) y)).trans (Nat.add_mod _ _ 2).symm)
  | mul _ _ x y =>
    exact (Nat.mul_mod _ _ 2).trans
      ((congrArg (fun z => z % 2) (congr (congrArg Nat.mul x) y)).trans (Nat.mul_mod _ _ 2).symm)

theorem noUnitVector : ¬ Gen EvenFamily (fun i : Fin 3 => if i = 1 then 1 else 0) :=
  fun h => absurd (parity h 0 1) (by decide)

def UnionOf (A : V J → Prop) (S : J → Prop) : Prop :=
  ∀ i, S i → ∃ w, A w ∧ w i ≠ 0 ∧ ∀ j, w j ≠ 0 → S j

inductive Meet (A : V J → Prop) : (J → Prop) → Prop where
  | leaf {S : J → Prop} : UnionOf A S → Meet A S
  | both {S T : J → Prop} : Meet A S → Meet A T → Meet A (fun i => S i ∧ T i)

theorem transport {A : V J → Prop} {S T : J → Prop} (h : Meet A S) (e : ∀ i, S i ↔ T i) :
    Meet A T := (funext fun i => propext (e i) : S = T) ▸ h

theorem unionLeaf {A : V J → Prop} {S T : J → Prop} (h : UnionOf A S) (g : Meet A T) :
    Meet A (fun i => S i ∨ T i) := by
  induction g with
  | leaf u =>
    apply Meet.leaf; rintro i (a | a)
    · obtain ⟨w, b, c, d⟩ := h i a; exact ⟨w, b, c, fun j z => Or.inl (d j z)⟩
    · obtain ⟨w, b, c, d⟩ := u i a; exact ⟨w, b, c, fun j z => Or.inr (d j z)⟩
  | both _ _ x y => exact transport (.both x y) (fun _ => or_and_left.symm)

theorem unionMeet {A : V J → Prop} {S T : J → Prop} (h : Meet A S) (g : Meet A T) :
    Meet A (fun i => S i ∨ T i) := by
  induction h with
  | leaf u => exact unionLeaf u g
  | both _ _ x y => exact transport (.both x y) (fun _ => and_or_right.symm)

def Offset (A : V J → Prop) (v : V J) : Prop :=
  ∃ c : Nat, (∀ i, c ≤ v i) ∧ Meet A (fun i => c < v i)

theorem constantOffset (A : V J → Prop) (c : Nat) : Offset A (fun _ => c) :=
  ⟨c, fun _ => Nat.le_refl _, .leaf fun _ h => (Nat.lt_irrefl c h).elim⟩

theorem necessary {A : V J → Prop} {v : V J} (h : Gen (Recover A) v) : Offset A v := by
  induction h with
  | gen g =>
    refine ⟨0, fun _ => Nat.zero_le _, .leaf fun i hi => ?_⟩
    obtain ⟨w, a, b, c⟩ := (unionCriterion _ _).mp g i (Nat.ne_of_gt hi)
    exact ⟨w, a, b, fun j d => Nat.pos_of_ne_zero (c j d)⟩
  | zero => exact constantOffset A 0
  | one => exact constantOffset A 1
  | add _ _ x y =>
    obtain ⟨a, p, u⟩ := x; obtain ⟨b, q, v⟩ := y
    refine ⟨a + b, fun i => Nat.add_le_add (p i) (q i), transport (unionMeet u v) fun i => ?_⟩
    have := p i; have := q i; dsimp only; omega
  | @mul f g _ _ x y =>
    obtain ⟨a, p, u⟩ := x; obtain ⟨b, q, v⟩ := y
    refine ⟨a * b, fun i => Nat.mul_le_mul (p i) (q i), ?_⟩
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        exact transport (.both u v) fun i => by simp [Nat.mul_eq_zero, not_or, Nat.pos_iff_ne_zero]
      · exact transport u fun i => by
          have hg : 0 < g i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hb) (q i)
          simp [Nat.mul_eq_zero, Nat.pos_iff_ne_zero, Nat.ne_of_gt hg]
    · by_cases hb : b = 0
      · subst b
        exact transport v fun i => by
          have hf : 0 < f i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) (p i)
          simp [Nat.mul_eq_zero, Nat.pos_iff_ne_zero, Nat.ne_of_gt hf]
      · refine transport (unionMeet u v) fun i => ⟨?_, ?_⟩
        · rintro (l | l)
          · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l (Nat.pos_of_ne_zero hb))
              (Nat.mul_le_mul_left _ (q i))
          · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (Nat.pos_of_ne_zero ha))
              (Nat.mul_le_mul_right _ (p i))
        · intro lt; have e := p i; have d := q i
          by_cases h1 : a = f i
          · by_cases h2 : b = g i
            · rw [h1, h2] at lt; exact (Nat.lt_irrefl _ lt).elim
            · exact Or.inr (by omega)
          · exact Or.inl (by omega)

theorem realizeMeet {A : V J → Prop} {S : J → Prop} (h : Meet A S) (v : V J)
    (e : ∀ i, S i ↔ v i ≠ 0) : Gen (Recover A) v := by
  classical
  induction h generalizing v with
  | leaf u =>
    apply Gen.gen; apply (unionCriterion _ _).mpr; intro i hi
    obtain ⟨w, a, b, c⟩ := u i ((e i).mpr hi)
    exact ⟨w, a, b, fun j d => (e j).mp (c j d)⟩
  | @both P Q _ _ x y =>
    let f := fun i => if P i then (if Q i then v i else 1) else 0
    let g := fun i => if Q i then 1 else 0
    have a := x f (fun i => by have k := e i; by_cases p : P i <;> by_cases q : Q i <;> simp_all [f])
    have b := y g (fun i => by simp [g])
    have z : (fun i => f i * g i) = v := funext fun i => by
      have k := e i; by_cases p : P i <;> by_cases q : Q i <;> simp_all [f, g]
    exact z ▸ Gen.mul a b

theorem numeral (A : V J → Prop) (c : Nat) : Gen A (fun _ => c) := by
  induction c with | zero => exact .zero | succ _ ih => exact .add ih .one

theorem repair (A : V J → Prop) (v : V J) : Gen (Recover A) v ↔ Offset A v := by
  refine ⟨necessary, ?_⟩
  rintro ⟨c, h, m⟩
  have r := realizeMeet m (fun i => v i - c) (fun i => by omega)
  have e : (fun i => c + (v i - c)) = v := funext fun i => by have := h i; omega
  exact e ▸ Gen.add (numeral _ c) r

end SupportRepair
end Algebra

/-! ## 3. `Aleph.Chains` — Monotone Tables, EK/Unit/Base Obstructions -/

namespace Chains
section
variable {X C I : Type}

def Edge (r : X → X → Prop) (q : X → C) (c d : C) : Prop :=
  ∃ x y, r x y ∧ q x = c ∧ q y = d

inductive Path (e : C → C → Prop) : C → C → Prop where
  | stay (x : C) : Path e x x
  | step {x y z : C} : Path e x y → e y z → Path e x z

theorem trans {e : C → C → Prop} {x y z : C} (p : Path e x y) (h : Path e y z) :
    Path e x z := by
  induction h with | stay => exact p | step _ a ih => exact .step ih a

theorem least (e s : C → C → Prop) (ref : ∀ c, s c c)
    (tr : ∀ x y z, s x y → s y z → s x z) (sub : ∀ x y, e x y → s x y)
    {x y : C} (p : Path e x y) : s x y := by
  induction p with | stay => exact ref _ | step _ a ih => exact tr _ _ _ ih (sub _ _ a)

theorem antisymm (r : X → X → Prop) (q : X → C) (f : C → I → Nat)
    (sep : ∀ c d, (∀ i, f c i = f d i) → c = d)
    (mono : ∀ x y, r x y → ∀ i, f (q x) i ≤ f (q y) i)
    (c d : C) (a : Path (Edge r q) c d) (b : Path (Edge r q) d c) : c = d := by
  apply sep; intro i
  have h : ∀ u v, Edge r q u v → f u i ≤ f v i := by
    rintro _ _ ⟨x, y, t, rfl, rfl⟩; exact mono x y t i
  have m := @least C (Edge r q) (fun u v => f u i ≤ f v i)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans) h
  exact Nat.le_antisymm (m a) (m b)

inductive Cell where | a00 | a11 | a01 | a22 | a12 | a02
def endpoints : Cell → Nat × Nat
  | .a00 => (0, 0) | .a11 => (1, 1) | .a01 => (0, 1)
  | .a22 => (2, 2) | .a12 => (1, 2) | .a02 => (0, 2)
def inside (x y : Cell) : Prop :=
  (endpoints y).1 ≤ (endpoints x).1 ∧ (endpoints x).2 ≤ (endpoints y).2
def rank : Cell → Nat
  | .a00 => 1 | .a12 => 3 | .a02 => 4 | _ => 2

theorem broken : Edge inside rank 1 2 ∧ Edge inside rank 2 3 ∧ ¬ Edge inside rank 1 3 := by
  refine ⟨⟨.a00, .a01, by unfold inside; decide, rfl, rfl⟩,
          ⟨.a22, .a12, by unfold inside; decide, rfl, rfl⟩, ?_⟩
  rintro ⟨x, y, h, hx, hy⟩; cases x <;> cases y <;> simp [rank, inside, endpoints] at *

abbrev Table := Nat → Nat → Nat
def code (a b : Nat) : Nat × Nat := (max 1 a, max 1 b)
def lengthCode (a b : Nat) : Nat := max 1 b + 1 - max 1 a

theorem pair (a b c d : Nat) (h : a ≤ b) (g : c ≤ d) :
    code a b = code c d ↔ max 1 b = max 1 d ∧ lengthCode a b = lengthCode c d := by
  simp only [code, Prod.mk.injEq, lengthCode]; omega

structure Law (n : Nat) (L : Table) : Prop where
  below    : ∀ a b, a ≤ n → b < a → L a b = 0
  positive : ∀ a b, a ≤ b → b ≤ n → 1 ≤ L a b
  bound    : ∀ a b, a ≤ b → b ≤ n → L a b ≤ n
  mono     : ∀ a b c d, c ≤ a → a ≤ b → b ≤ d → d ≤ n → L a b ≤ L c d

def UnitRow (n : Nat) (L : Table) : Prop := ∀ b, 1 ≤ b → b ≤ n → L 1 b = b
def Base (n : Nat) (L : Table) : Prop := ∀ a b, a ≤ b → b ≤ n → L a b ≤ max 1 b
def EK (n : Nat) (L : Table) : Prop :=
  ∀ x u v, x ≤ n → u ≤ v → v ≤ n → L u v ≤ L (L x u) (L x v)
def Faithful (n : Nat) (L : Table) : Prop :=
  ∀ a b c d, a ≤ b → b ≤ n → c ≤ d → d ≤ n → (L a b = L c d ↔ code a b = code c d)

theorem forced {n : Nat} {L : Table} (law : Law n L) (unit : UnitRow n L) (base : Base n L)
    (a b : Nat) (ab : a ≤ b) (bn : b ≤ n) (ha : a ≤ 1) : L a b = max 1 b := by
  have p := law.positive a b ab bn; have t := base a b ab bn
  by_cases e : b = 0
  · omega
  · have u := unit b (by omega) bn
    have m := law.mono 1 b a b ha (by omega) (by omega) bn; omega

theorem oldBound {n : Nat} {L : Table} (law : Law n L) (ek : EK n L) (a b : Nat)
    (ab : a ≤ b) (bn : b < n) : L a b ≤ L 0 0 := by
  have h := ek n a b (by omega) ab (by omega)
  rw [law.below n a (by omega) (by omega), law.below n b (by omega) bn] at h; exact h

theorem row {n : Nat} {L : Table} (law : Law n L) (ek : EK n L) (b : Nat) (bn : b < n) :
    L 0 b = L 0 0 :=
  Nat.le_antisymm (oldBound law ek 0 b (by omega) bn)
    (law.mono 0 0 0 b (by omega) (by omega) (by omega) (by omega))

theorem obstruction {n : Nat} {L : Table} (law : Law n L) (ek : EK n L) (hn : 3 ≤ n) :
    ¬ Faithful 2 L := by
  intro f
  have a := oldBound law ek 1 2 (by decide) hn
  have b := law.mono 1 1 1 2 (by decide) (by decide) (by decide) (by omega)
  have c := (f 0 0 1 1 (by decide) (by decide) (by decide) (by decide)).mpr rfl
  have d := (f 1 1 1 2 (by decide) (by decide) (by decide) (by decide)).mp (by omega)
  exact absurd d (by decide)

theorem unitObstruction {n : Nat} {L : Table} (law : Law n L) (unit : UnitRow n L) (hn : 2 ≤ n) :
    ¬ Faithful 2 L := by
  intro f
  have h := law.positive 2 2 (by decide) hn
  have m := law.mono 2 2 1 2 (by decide) (by decide) (by decide) hn
  have u := unit 2 (by decide) hn; have v := unit 1 (by decide) (by omega)
  have a : L 2 2 ≠ L 1 1 := fun e => absurd ((f 2 2 1 1 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have b : L 2 2 ≠ L 1 2 := fun e => absurd ((f 2 2 1 2 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  omega

theorem noThree {n : Nat} {L M : Table} (law : Law n L) (big : Law (n + 2) M)
    (ek : EK (n + 2) M) (unit : UnitRow (n + 2) M) (same : L 0 0 = M 0 0) : False := by
  have a := law.bound 0 0 (by omega) (by omega)
  have b := oldBound big ek 1 (n + 1) (by omega) (by omega)
  have c := unit (n + 1) (by omega) (by omega); omega

theorem baseDichotomy {n : Nat} {L : Table} (law : Law n L) (base : Base n L) (ek : EK n L) :
    ∀ a b, a ≤ b → b ≤ n → L a b = if b = n ∧ 1 < L 0 n then n else 1 := by
  have low := base 0 0 (by omega) (by omega)
  intro a b ab bn
  have p := law.positive a b ab bn; have m := law.mono a b 0 n (by omega) ab bn (by omega)
  split
  · rename_i h
    have t := ek n 0 n (by omega) (by omega) (by omega)
    have u := law.positive 0 n (by omega) (by omega)
    have v := law.bound n n (by omega) (by omega)
    have s : L n n = n := by
      by_cases he : L n n = n
      · exact he
      · rw [law.below n 0 (by omega) (by omega)] at t
        have w := oldBound law ek 0 (L n n) (by omega) (by omega); omega
    have w := law.mono n n a b (by omega) (by omega) (by omega) bn
    have k := law.bound a b ab bn; omega
  · rename_i h
    by_cases e : b = n
    · omega
    · have w := oldBound law ek a b ab (by omega); omega

def right (a b : Nat) : Nat := if a ≤ b then max 1 b else 0
def width (a b : Nat) : Nat := if a ≤ b then lengthCode a b else 0
def Family (n : Nat) (t : Table) : Prop := Law n t ∧ UnitRow n t ∧ Base n t

theorem rightMember {n : Nat} (hn : 1 ≤ n) : Family n right := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
    intros <;> unfold right <;> split <;> (try split) <;> omega

theorem widthMember {n : Nat} (hn : 1 ≤ n) : Family n width := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
    intros <;> simp only [width, lengthCode] <;> split <;> (try split) <;> omega

theorem normal {n : Nat} {L : Table} (g : Family n L) (a b : Nat)
    (ab : a ≤ b) (bn : b ≤ n) (hn : 1 ≤ n) : L a b = L (max 1 a) (max 1 b) := by
  by_cases h : a ≤ 1
  · rw [forced g.1 g.2.1 g.2.2 a b ab bn h, Nat.max_eq_left h]
    exact (g.2.1 _ (by omega) (by omega)).symm
  · rw [Nat.max_eq_right (by omega : 1 ≤ a), Nat.max_eq_right (by omega : 1 ≤ b)]

theorem commonKernel {n : Nat} (hn : 1 ≤ n) (a b c d : Nat)
    (ab : a ≤ b) (bn : b ≤ n) (cd : c ≤ d) (dn : d ≤ n) :
    (∀ t, Family n t → t a b = t c d) ↔ code a b = code c d := by
  constructor
  · intro h
    have x := h right (rightMember hn); have y := h width (widthMember hn)
    simp only [right, width, ab, cd, if_true] at x y
    exact (pair a b c d ab cd).mpr ⟨x, y⟩
  · intro e t g
    rw [normal g a b ab bn hn, normal g c d cd dn hn]
    exact congrArg (fun p => t p.1 p.2) e

theorem baseObstruction {n : Nat} {L : Table} (law : Law n L) (base : Base n L) (hn : 2 ≤ n) :
    ¬ Faithful 2 L := by
  intro f
  have b : ∀ i, i ≤ 2 → L i 2 = 1 ∨ L i 2 = 2 := fun i h => by
    have := law.positive i 2 h hn; have := base i 2 h hn; omega
  have p := law.positive 0 0 (by decide) (by omega); have q := base 0 0 (by decide) (by omega)
  have x : L 1 2 ≠ L 0 0 := fun e => absurd ((f 1 2 0 0 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have y : L 2 2 ≠ L 0 0 := fun e => absurd ((f 2 2 0 0 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have z : L 1 2 ≠ L 2 2 := fun e => absurd ((f 1 2 2 2 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have h := b 1 (by decide); have j := b 2 (by decide); omega

end
end Chains

/-! ## 4. `Aleph.Capacity` — Constructive Pigeonhole & Minimal Lawful Lifts -/

namespace Capacity

universe u v w

structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr       : Type v
  rep        : X → Expr

structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs    : Nat
  countLaw       : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed     : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed          : S.Expr → S'.Expr
  retract        : S'.Expr → Option S.Expr
  retract_iff    : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj  : addedGlyphs = 0 → Function.Surjective embed
  forget         : S'.Expr → S.Expr
  forget_rep     : ∀ x, forget (S'.rep x) = S.rep x

def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  AlephCore.Kernel.FiberConstant S'.rep need

structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass X Y S need) where
  | eliminate (S' : Stage.{u, v} X) (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0) (admitted : C.Admissible S' lift) (resolved : Resolves need S')
  | minimalLift (k : Nat) (kPos : 0 < k) (S' : Stage.{u, v} X) (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k) (admitted : C.Admissible S' lift) (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
      C.Admissible S' lift → ¬ Resolves need S')

structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage  : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)), findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by cases h
  | k + 1, hk, i, h => by
    simp only [findHit] at h
    split at h
    · injection h with hEq; subst hEq; assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1), findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i.val)
  | k + 1, hk, h, i, hi => by
    simp only [findHit] at h
    split at h
    · cases h
    · rename_i hNe
      cases Nat.lt_succ_iff_lt_or_eq.mp hi with
      | inl hLt => exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      | inr hEq => have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq; subst hIdx; exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if hLt : y.val < lastVal.val then
    ⟨y.val, Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ lastVal.isLt)⟩
  else
    ⟨y.val - 1, by
      have hGt : lastVal.val < y.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (fun hv => hy (Fin.ext hv.symm))
      exact Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) hGt) y.isLt⟩

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal := congrArg Fin.val hEq
  dsimp only [shrinkVal] at hVal
  by_cases h1 : y₁.val < lastVal.val <;> by_cases h2 : y₂.val < lastVal.val
  · simp only [dif_pos h1, dif_pos h2] at hVal; exact Fin.ext hVal
  · simp only [dif_pos h1, dif_neg h2] at hVal
    have : lastVal.val < y₂.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun hv => hy₂ (Fin.ext hv.symm))
    omega
  · simp only [dif_neg h1, dif_pos h2] at hVal
    have : lastVal.val < y₁.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun hv => hy₁ (Fin.ext hv.symm))
    omega
  · simp only [dif_neg h1, dif_neg h2] at hVal
    have : lastVal.val < y₁.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun hv => hy₁ (Fin.ext hv.symm))
    have : lastVal.val < y₂.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun hv => hy₂ (Fin.ext hv.symm))
    exact Fin.ext (by omega)

/-- Constructive finite pigeonhole (`0 Classical.choice`, `0 propext`). -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hS : findHit f lastVal (n + 1) (Nat.le_refl _) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt i.isLt),
              findHit_some f lastVal (n + 1) (Nat.le_refl _) i hS⟩
    | none =>
      have hAv : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal :=
        fun i => findHit_none f lastVal (n + 1) (Nat.le_refl _) hS i i.isLt
      rcases fin_pigeonhole (fun i => shrinkVal lastVal (f i.castSucc) (hAv i)) with ⟨i, j, hNe, hEq⟩
      refine ⟨i.castSucc, j.castSucc, fun h => hNe (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)),
              shrinkVal_inj (hAv i) (hAv j) hEq⟩

theorem ch03_alone_no_demand :
    ∃ T : WitnessTower.{0, 0} Unit, ∀ n, (T.liftAt n).addedGlyphs = 0 := by
  let S₀ : Stage.{0, 0} Unit := ⟨0, Unit, fun _ => ()⟩
  let L₀ : LawfulLift S₀ S₀ :=
    ⟨0, rfl, id, fun _ _ h => h, id, some,
     fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩,
     fun _ u => ⟨u, rfl⟩, id, fun _ => rfl⟩
  exact ⟨⟨fun _ => S₀, fun _ => L₀⟩, fun _ => rfl⟩

theorem empty_expr_no_lawful_lift_to_unit :
    let S0 : Stage.{0, 0} Empty := ⟨0, Empty, id⟩
    let S1 : Stage.{0, 0} Empty := ⟨1, Unit, Empty.elim⟩
    ¬ Nonempty (LawfulLift S0 S1) := fun ⟨l⟩ => nomatch (l.forget ())

theorem counting_obstruction_at_stage {n : Nat}
    (S : Stage.{0, 0} (Fin (n + 1))) (hCnt : S.glyphCount = n) (hCap : HasCapacity id S) :
    AlephCore.Kernel.ExistsPair S.rep (id : Fin (n + 1) → Fin (n + 1)) ∧
    ¬ AlephCore.Kernel.Factors S.rep (id : Fin (n + 1) → Fin (n + 1)) ∧
    ¬ Resolves (id : Fin (n + 1) → Fin (n + 1)) S := by
  rcases hCap with ⟨code, hInj⟩
  rcases fin_pigeonhole (fun i => ⟨(code (S.rep i)).val, Nat.lt_of_lt_of_eq (code (S.rep i)).isLt hCnt⟩) with
    ⟨i, j, hNe, hEq⟩
  have hCodeVals : (code (S.rep i)).val = (code (S.rep j)).val := by
    simpa using (Fin.ext_iff.mp hEq)
  have hCode : code (S.rep i) = code (S.rep j) := Fin.ext hCodeVals
  have hRep : S.rep i = S.rep j := hInj hCode
  exact ⟨⟨i, j, hRep, hNe⟩, AlephCore.Kernel.O_blocks_factors ⟨hRep, hNe⟩, fun hRes => hNe (hRes i j hRep)⟩

def minimalCountingStep (n : Nat) (repS : Fin (n + 2) → Fin (n + 1)) :
    let S : Stage.{0, 0} (Fin (n + 2)) := ⟨n + 1, Fin (n + 1), repS⟩
    let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := ⟨fun S' _ => HasCapacity id S'⟩
    EvolutionStep S id C :=
  let S : Stage.{0, 0} (Fin (n + 2)) := ⟨n + 1, Fin (n + 1), repS⟩
  let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := ⟨fun S' _ => HasCapacity id S'⟩
  let S' : Stage.{0, 0} (Fin (n + 2)) := ⟨n + 2, Fin (n + 2), id⟩
  let lift : LawfulLift S S' :=
    ⟨1, rfl, Fin.castSucc,
     fun _ _ h => Fin.ext (congrArg (fun z : Fin (n + 2) => z.val) h), Fin.castSucc,
     fun y => if h : y.val < n + 1 then some ⟨y.val, h⟩ else none,
     fun e' e => ⟨
       (fun h => by
         split at h
         · injection h with heq
           subst heq
           exact Fin.ext rfl
         · cases h),
       (fun h => by
         subst h
         split
         · rfl
         · rename_i hnl
           exact absurd e.isLt hnl)⟩,
     fun hz => absurd hz (Nat.succ_ne_zero 0), repS, fun _ => rfl⟩
  .minimalLift 1 (Nat.zero_lt_succ 0) S' lift rfl ⟨id, fun _ _ h => h⟩ (fun _ _ h => h)
    (fun S₀ l₀ hAdm hRes => by
      cases hz : l₀.addedGlyphs with
      | zero =>
        have hCnt : S₀.glyphCount = n + 1 := by rw [l₀.countLaw, hz, Nat.add_zero]
        exact absurd hRes (counting_obstruction_at_stage S₀ hCnt hAdm).2.2
      | succ m => exact Nat.succ_le_succ (Nat.zero_le m))

theorem counting_forces_minimal_lift (n : Nat) (repS : Fin (n + 2) → Fin (n + 1)) :
    let S : Stage.{0, 0} (Fin (n + 2)) := ⟨n + 1, Fin (n + 1), repS⟩
    let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := ⟨fun S' _ => HasCapacity id S'⟩
    ∃ step : EvolutionStep S id C, match step with | .minimalLift k .. => k = 1 | _ => False :=
  ⟨minimalCountingStep n repS, by simp [minimalCountingStep]⟩

end Capacity

/-! ## 5. `Aleph.Erasure` — Deductive Closure, Hitting Sets, Retention & Optimal Run -/

namespace Erasure

section Support
variable {X R : Type}

structure Rules (X R : Type) where
  arity : R → Nat
  premise : (r : R) → Fin (arity r) → X
  output : R → X

inductive Tree (F : Rules X R) : X → Type
  | leaf (x : X) : Tree F x
  | node (r : R) (sub : ∀ i, Tree F (F.premise r i)) : Tree F (F.output r)

def used {F : Rules X R} : {x : X} → Tree F x → List (Sum X R)
  | _, .leaf a => [.inl a]
  | _, .node r sub => .inr r :: (List.finRange (F.arity r)).flatMap (fun i => used (sub i))

abbrev Live {F : Rules X R} (A : Sum X R → Prop) {x : X} (t : Tree F x) : Prop :=
  ∀ z ∈ used t, A z

inductive Cl (F : Rules X R) (A : Sum X R → Prop) : X → Prop
  | base (x : X) : A (.inl x) → Cl F A x
  | fire (r : R) : A (.inr r) → (∀ i, Cl F A (F.premise r i)) → Cl F A (F.output r)

theorem sound {F : Rules X R} {A : Sum X R → Prop} {x : X}
    (t : Tree F x) (v : Live A t) : Cl F A x := by
  induction t with
  | leaf a => exact .base a (v _ (List.Mem.head _))
  | node r sub ih =>
    apply Cl.fire r (v _ (List.Mem.head _))
    intro i; apply ih i; intro z hz; apply v; rw [used]
    exact List.Mem.tail _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hz⟩)

theorem collect {n : Nat} {B : Fin n → Type} (P : (i : Fin n) → B i → Prop)
    (h : ∀ i, ∃ b, P i b) : ∃ g : ∀ i, B i, ∀ i, P i (g i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := h 0
    obtain ⟨g, hg⟩ := ih (B := fun i => B i.succ) (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases b g, fun i => ?_⟩
    cases i using Fin.cases with | zero => exact hb | succ i => exact hg i

theorem complete {F : Rules X R} {A : Sum X R → Prop} {x : X}
    (h : Cl F A x) : ∃ t : Tree F x, Live A t := by
  induction h with
  | base x hx => exact ⟨.leaf x, by simpa [Live, used]⟩
  | fire r hr _ ih =>
    obtain ⟨sub, ok⟩ := collect (B := fun i => Tree F (F.premise r i)) (fun _ t => Live A t) ih
    refine ⟨.node r sub, fun z hz => ?_⟩
    rw [used] at hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hr
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h; exact ok i z hi

def Model (F : Rules X R) (A : Sum X R → Prop) (P : X → Prop) : Prop :=
  (∀ x, A (.inl x) → P x) ∧ (∀ r, A (.inr r) → (∀ i, P (F.premise r i)) → P (F.output r))

theorem least {F : Rules X R} {A : Sum X R → Prop} {x : X} {P : X → Prop}
    (m : Model F A P) (h : Cl F A x) : P x := by
  induction h with
  | base a h => exact m.1 a h
  | fire r hr _ ih => exact m.2 r hr ih

def Safe (P N : X → Prop) : Prop := ∀ x, N x → ¬ P x
abbrev Sub {T : Type} (U V : T → Prop) : Prop := ∀ t, U t → V t

theorem mono {F : Rules X R} {A B : Sum X R → Prop} (inc : Sub A B) : Sub (Cl F A) (Cl F B) :=
  fun _ h => least ⟨fun y a => Cl.base y (inc _ a), fun r a => Cl.fire r (inc _ a)⟩ h

theorem completion (F : Rules X R) (A : Sum X R → Prop) (N : X → Prop) :
    (∃ P, Model F A P ∧ Safe P N) ↔ Safe (Cl F A) N :=
  ⟨fun ⟨_, m, h⟩ y ny cy => h y ny (least m cy), fun h => ⟨Cl F A, ⟨Cl.base, Cl.fire⟩, h⟩⟩

def cut (A : Sum X R → Prop) (W : Sum X R → Bool) (z : Sum X R) : Prop :=
  A z ∧ W z = false

theorem replay {F : Rules X R} {A : Sum X R → Prop} {x : X} (W : Sum X R → Bool) :
    Cl F (cut A W) x ↔ ∃ t : Tree F x, Live A t ∧ (used t).any W = false := by
  constructor
  · intro h; obtain ⟨t, ht⟩ := complete h
    exact ⟨t, fun z hz => (ht z hz).1,
      List.any_eq_false.mpr fun z hz e => Bool.false_ne_true ((ht z hz).2.symm.trans e)⟩
  · rintro ⟨t, ht, un⟩
    exact sound t fun z hz => ⟨ht z hz, Bool.eq_false_iff.mpr ((List.any_eq_false.mp un) z hz)⟩

def Hits (F : Rules X R) (A : Sum X R → Prop) (N : X → Prop) (W : Sum X R → Bool) : Prop :=
  ∀ y, N y → ∀ t : Tree F y, Live A t → ∃ z ∈ used t, W z = true

theorem hitting {F : Rules X R} {A : Sum X R → Prop} (N : X → Prop) (W : Sum X R → Bool) :
    Safe (Cl F (cut A W)) N ↔ Hits F A N W := by
  constructor
  · intro ok y ny t ht
    apply List.any_eq_true.mp
    cases h : (used t).any W with
    | true => rfl
    | false => exact False.elim (ok y ny ((replay W).mpr ⟨t, ht, h⟩))
  · intro hits y ny cy
    obtain ⟨t, ht, free⟩ := (replay W).mp cy
    exact Bool.false_ne_true (free.symm.trans (List.any_eq_true.mpr (hits y ny t ht)))

theorem lawful {F : Rules X R} {A : Sum X R → Prop} (N K : X → Prop) (W : Sum X R → Bool) :
    (Safe (Cl F (cut A W)) N ∧ (∀ y, K y → Cl F (cut A W) y)) ↔
    (Hits F A N W ∧ ∀ y, K y → ∃ t : Tree F y, Live A t ∧ (used t).any W = false) :=
  ⟨fun h => ⟨(hitting N W).mp h.1, fun y k => (replay W).mp (h.2 y k)⟩,
   fun h => ⟨(hitting N W).mpr h.1, fun y k => (replay W).mpr (h.2 y k)⟩⟩

theorem coreTest (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop) :
    (∃ B, Sub D B ∧ Sub B A ∧ Safe (Cl F B) N ∧ Sub K (Cl F B)) ↔
    (Sub D A ∧ ∃ S, Sub S A ∧ Sub K (Cl F S) ∧ Safe (Cl F (fun z => D z ∨ S z)) N) := by
  constructor
  · rintro ⟨B, db, ba, safe, keep⟩
    exact ⟨fun z h => ba z (db z h), B, ba, keep,
      fun y ny cy => safe y ny (mono (B := B) (fun z h => h.elim (db z) id) y cy)⟩
  · rintro ⟨da, S, sa, keep, safe⟩
    exact ⟨fun z => D z ∨ S z, fun _ h => .inl h, fun z h => h.elim (da z) (sa z), safe,
      fun y k => mono (A := S) (fun _ h => .inr h) y (keep y k)⟩

def trim (F : Rules X R) (B D : Sum X R → Prop) (K : X → Prop) (z : Sum X R) : Prop :=
  D z ∨ ∃ y, K y ∧ ∃ t : Tree F y, Live B t ∧ z ∈ used t

theorem trimSafe {F : Rules X R} {A : Sum X R → Prop} (D : Sum X R → Prop)
    (N K : X → Prop) (db : Sub D A) (ok : Safe (Cl F A) N) (keep : Sub K (Cl F A)) :
    Sub (trim F A D K) A ∧ Safe (Cl F (trim F A D K)) N ∧ Sub K (Cl F (trim F A D K)) := by
  have sub : Sub (trim F A D K) A := by
    intro z hz
    rcases hz with d | ⟨_, _, _, live, hz⟩
    · exact db z d
    · exact live z hz
  refine ⟨sub, fun y ny cy => ok y ny (mono sub y cy), fun y ky => ?_⟩
  obtain ⟨t, ht⟩ := complete (keep y ky)
  exact sound t fun z hz => Or.inr ⟨y, ky, t, ht, hz⟩

structure Feasible (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop)
    (B : Sum X R → Prop) : Prop where
  required : Sub D B
  old : Sub B A
  fixed : ∀ r, A (.inr r) → B (.inr r)
  safe : Safe (Cl F B) N
  positive : Sub K (Cl F B)

def Maximal (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop)
    (B : Sum X R → Prop) : Prop :=
  Feasible F A D N K B ∧ ∀ C, Feasible F A D N K C → Sub B C → Sub C B

def saturate (F : Rules X R) (A B : Sum X R → Prop) : Sum X R → Prop
  | .inl x => A (.inl x) ∧ Cl F B x
  | .inr r => A (.inr r)

theorem restoration {F : Rules X R} {A D B : Sum X R → Prop} {N K : X → Prop}
    (h : Feasible F A D N K B) :
    Sub B (saturate F A B) ∧ Sub (Cl F (saturate F A B)) (Cl F B) ∧
    Feasible F A D N K (saturate F A B) := by
  have add : Sub B (saturate F A B) := by
    intro z hz
    cases z with
    | inl x => exact ⟨h.old _ hz, Cl.base x hz⟩
    | inr r => exact h.old _ hz
  have back : Sub (Cl F (saturate F A B)) (Cl F B) :=
    fun _ p => least (A := saturate F A B) ⟨fun _ hz => hz.2, fun r hr => Cl.fire r (h.fixed r hr)⟩ p
  refine ⟨add, back,
    ⟨fun z d => add z (h.required z d), ?_, fun _ => id,
     fun x n p => h.safe x n (back x p), fun x k => mono add x (h.positive x k)⟩⟩
  intro z hz
  cases z with
  | inl _ => exact hz.1
  | inr _ => exact hz

theorem retainedExactly {F : Rules X R} {A D B : Sum X R → Prop} {N K : X → Prop}
    (h : Maximal F A D N K B) (x : X) : B (.inl x) ↔ A (.inl x) ∧ Cl F B x := by
  obtain ⟨add, _, feas⟩ := restoration h.1; exact ⟨add _, h.2 _ feas add (.inl x)⟩

def possible (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop) (z : Sum X R) : Prop :=
  ∃ B, Feasible F A D N K B ∧ B z

theorem greatestTest {F : Rules X R} {A D B : Sum X R → Prop} {N K : X → Prop}
    (h : Feasible F A D N K B) :
    (∃ G, Feasible F A D N K G ∧ ∀ C, Feasible F A D N K C → Sub C G) ↔
    Safe (Cl F (possible F A D N K)) N := by
  constructor
  · rintro ⟨G, hg, top⟩
    have inc : Sub (possible F A D N K) G := fun z ⟨C, hc, c⟩ => top C hc z c
    exact fun y n cy => hg.safe y n (mono inc y cy)
  · intro safe
    have inc : ∀ C, Feasible F A D N K C → Sub C (possible F A D N K) :=
      fun C hc _ c => ⟨C, hc, c⟩
    exact ⟨_, ⟨fun z hz => inc B h z (h.required z hz), fun z ⟨_, hc, c⟩ => hc.old z c,
      fun r hr => inc B h _ (h.fixed r hr), safe, fun x k => mono (inc B h) x (h.positive x k)⟩, inc⟩

def loop : Rules Unit Unit := ⟨fun _ => 1, fun _ _ => (), fun _ => ()⟩
def onlyRule : Sum Unit Unit → Prop | .inl _ => False | .inr _ => True
theorem cycle : ¬ Cl loop onlyRule () :=
  fun h => least (P := fun _ => False) ⟨fun _ a => a, fun _ _ hs => hs ⟨0, Nat.zero_lt_succ 0⟩⟩ h

end Support

section Search
variable {M S G : Type}

def best (ok : M → Bool) (price : M → Nat) : List M → Option M
  | [] => none
  | m :: ms =>
    let tail := best ok price ms
    if ok m then
      match tail with
      | none => some m
      | some b => if price m ≤ price b then some m else some b
    else tail

def Spec (ok : M → Bool) (price : M → Nat) (ms : List M) : Option M → Prop
  | none => ∀ m ∈ ms, ok m ≠ true
  | some b => b ∈ ms ∧ ok b = true ∧ ∀ m ∈ ms, ok m = true → price b ≤ price m

theorem optimal (ok : M → Bool) (price : M → Nat) (ms : List M) :
    Spec ok price ms (best ok price ms) := by
  induction ms with
  | nil => intro _ h; cases h
  | cons m ms ih =>
    rw [best]
    cases ht : best ok price ms with
    | none =>
      rw [ht] at ih; change ∀ x ∈ ms, ok x ≠ true at ih
      by_cases hm : ok m = true
      · simp only [hm, ite_true]
        refine ⟨List.Mem.head _, hm, fun x hx good => ?_⟩
        rcases List.mem_cons.mp hx with rfl | h
        · exact Nat.le_refl _
        · exact False.elim (ih x h good)
      · simp only [hm]
        intro x hx; rcases List.mem_cons.mp hx with rfl | h
        · exact hm
        · exact ih x h
    | some b =>
      rw [ht] at ih; obtain ⟨mem, legal, low⟩ := ih
      have tail : price b ≤ price m ∨ ok m ≠ true → Spec ok price (m :: ms) (some b) := by
        intro h; refine ⟨List.Mem.tail _ mem, legal, fun x hx good => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.resolve_right (fun hn => hn good)
        · exact low x hx good
      by_cases hm : ok m = true
      · simp only [hm, ite_true]
        split
        · rename_i le
          refine ⟨List.Mem.head _, hm, fun x hx good => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl _
          · exact Nat.le_trans le (low x hx good)
        · rename_i gt; exact tail (.inl (by omega))
      · simp only [hm]; exact tail (.inr hm)

theorem refused {ok : M → Bool} {price : M → Nat} {ms : List M}
    (full : ∀ m, m ∈ ms) (h : best ok price ms = none) : ∀ m, ok m ≠ true := by
  have cert := optimal ok price ms; rw [h] at cert; exact fun m => cert m (full m)

structure Machine (S G M : Type) where
  run : S → M → S
  enabled : S → M → Prop
  retain : S → S → Prop
  goal : G → S → Prop

structure Step (D : Machine S G M) (s t : S) (g : G) (m : M) : Prop where
  blocked : ¬ D.goal g s
  permitted : D.enabled s m
  result : t = D.run s m
  retained : D.retain s t
  solved : D.goal g t

theorem changed {D : Machine S G M} {s t : S} {g : G} {m : M} (h : Step D s t g m) : s ≠ t :=
  fun eq => h.blocked (eq.symm ▸ h.solved)

inductive History (D : Machine S G M) : S → List (G × M) → S → Prop where
  | stop (s : S) : History D s [] s
  | next {s t u : S} {g : G} {m : M} {ms : List (G × M)} :
      Step D s t g m → History D t ms u → History D s ((g, m) :: ms) u

end Search

namespace Boundary
inductive Status where | absent | positive | negative | prohibited | clash
def read : Status → Bool × Bool
  | .absent => (false, false) | .positive => (true, false)
  | .negative | .prohibited => (false, true) | .clash => (true, true)
def add : Status → Status
  | .absent | .positive => .positive | .negative | .clash => .clash | .prohibited => .prohibited
def view (s : Status) := (read s, read (add s))

theorem five {s t : Status} (h : view s = view t) : s = t := by
  cases s <;> cases t <;> simp_all [view, read, add]

theorem noScalar (f : Nat × Nat → Nat)
    (reflect : ∀ x y, f x ≤ f y → x.1 ≤ y.1 ∧ x.2 ≤ y.2) : False := by
  rcases Nat.le_total (f (0, 1)) (f (1, 0)) with h | h
  · exact Nat.not_succ_le_zero 0 (reflect _ _ h).2
  · exact Nat.not_succ_le_zero 0 (reflect _ _ h).1
end Boundary

namespace Run
abbrev Mask := Bool × Bool × Bool
local instance (P : Mask → Prop) [∀ m, Decidable (P m)] : Decidable (∀ m, P m) :=
  decidable_of_iff (∀ i j k : Bool, P (i, j, k))
    ⟨fun h ⟨i, j, k⟩ => h i j k, fun h i j k => h (i, j, k)⟩

def a : Mask := (true, false, false)
def bc : Mask := (false, true, true)
def ac : Mask := (true, false, true)
def free : Mask := (false, false, false)
def masks : List Mask :=
  [free, a, (false, true, false), (false, false, true), (true, true, false), ac, bc, (true, true, true)]
theorem exhaustive : ∀ m : Mask, m ∈ masks := by decide

def size (m : Mask) : Nat := m.1.toNat + m.2.1.toNat + m.2.2.toNat
def price (m : Mask) : Nat := 4 * m.1.toNat + m.2.1.toNat + m.2.2.toNat
def subset (x y : Mask) : Bool := (!x.1 || y.1) && (!x.2.1 || y.2.1) && (!x.2.2 || y.2.2)
def clean (m : Mask) : Bool := (m.1 || m.2.1) && (m.1 || m.2.2)

inductive Atom where | A | B | C | X
def sys : Rules Atom Bool where
  arity _ := 2
  premise r i := if i.val = 0 then .A else if r then .C else .B
  output _ := .X

def stock (m : Mask) (on : Bool → Bool) : Sum Atom Bool → Prop
  | .inl .A => m.1 = false | .inl .B => m.2.1 = false
  | .inl .C => m.2.2 = false | .inl .X => False | .inr r => on r = true

def blocked (m : Mask) (on : Bool → Bool) : Bool :=
  (!on false || m.1 || m.2.1) && (!on true || m.1 || m.2.2)

theorem exact (m : Mask) (on : Bool → Bool) :
    (¬ Cl sys (stock m on) .X) ↔ blocked m on = true := by
  have hit : ∀ r, on r = true → m.1 = false →
      (if r then m.2.2 else m.2.1) = false → Cl sys (stock m on) .X := by
    intro r hr ha h; apply Cl.fire r hr; intro i; apply Cl.base; change Fin 2 at i
    by_cases e : i.val = 0
    · simpa [sys, e, stock] using ha
    · cases r <;> simpa [sys, e, stock] using h
  constructor
  · intro no
    have test : ∀ u v w : Bool, (u = true → v = false → w = false → False) → (!u || v || w) = true := by decide
    exact Bool.and_eq_true _ _ |>.mpr ⟨test _ _ _ (fun ha hb hc => no (hit false ha hb hc)),
                                       test _ _ _ (fun ha hb hc => no (hit true ha hb hc))⟩
  · intro ok h
    have model : Model sys (stock m on) (fun y => stock m on (.inl y)) := by
      refine ⟨fun _ hy => hy, fun r hr hp => ?_⟩
      have ha : m.1 = false := by
        simpa [sys, stock] using hp (⟨0, by simp [sys]⟩ : Fin (sys.arity r))
      change on r = true at hr
      cases r with
      | false =>
        have hb : m.2.1 = false := by
          simpa [sys, stock] using hp (⟨1, by simp [sys]⟩ : Fin (sys.arity false))
        simp [blocked, hr, ha, hb] at ok
      | true =>
        have hb : m.2.2 = false := by
          simpa [sys, stock] using hp (⟨1, by simp [sys]⟩ : Fin (sys.arity true))
        simp [blocked, hr, ha, hb] at ok
    exact least model h

theorem tradeoff :
    best clean size masks = some a ∧ best clean price masks = some bc := by decide

structure State where
  gone : Mask
  extra : Bool
  recorded : Bool

structure Policy where
  pinA : Bool
  pinB : Bool
inductive Goal where | safe | partner | record
inductive Move where | erase (w : Mask) | extend | publish deriving DecidableEq

def execute (s : State) : Move → State
  | .erase w => { s with gone := w } | .extend => { s with extra := true } | .publish => { s with recorded := true }
def enabled (s : State) : Move → Bool
  | .erase w => subset s.gone w && w != s.gone | .extend => !s.extra | .publish => !s.gone.1 && !s.recorded
def goal (s : State) : Goal → Bool
  | .safe => clean s.gone | .partner => s.gone.1 || !s.gone.2.1 || !s.gone.2.2 || s.extra | .record => s.recorded && !s.gone.1
def keep (p : Policy) (s t : State) : Bool :=
  (!p.pinA || !t.gone.1) && (!p.pinB || !t.gone.2.1) &&
  (!s.recorded || goal t .record) && (!goal s .safe || goal t .safe)
def machine (p : Policy) : Machine State Goal Move :=
  ⟨execute, fun s m => enabled s m = true, fun s t => keep p s t = true, fun g s => goal s g = true⟩
def ok (p : Policy) (s : State) (g : Goal) (m : Move) : Bool :=
  !goal s g && enabled s m && keep p s (execute s m) && goal (execute s m) g

theorem certified (p : Policy) (s : State) (g : Goal) (m : Move) :
    ok p s g m = true ↔ Step (machine p) s (execute s m) g m := by
  simp only [ok, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨⟨⟨b, e⟩, k⟩, g⟩ => ⟨Bool.eq_false_iff.mp b, e, rfl, k, g⟩,
         fun h => ⟨⟨⟨Bool.eq_false_iff.mpr h.blocked, h.permitted⟩, h.retained⟩, h.solved⟩⟩

def internal : List Move := (masks.map .erase) ++ [.publish]
def menu : List Move := .extend :: internal
def work (s : State) : Move → Nat | .erase w => size w - size s.gone | .extend => 1 | .publish => 0
def choose (p : Policy) (s : State) (g : Goal) := best (ok p s g) (work s) menu

theorem covers (m : Move) : m ∈ menu := by
  cases m with
  | erase w => simp [menu, internal, exhaustive w]
  | extend => simp [menu]
  | publish => simp [menu, internal]

theorem choiceSound {p : Policy} {s : State} {g : Goal} {m : Move} (h : choose p s g = some m) :
    Step (machine p) s (execute s m) g m ∧
    ∀ n, Step (machine p) s (execute s n) g n → work s m ≤ work s n := by
  have spec := optimal (ok p s g) (work s) menu; unfold choose at h; rw [h] at spec
  exact ⟨(certified _ _ _ _).mp spec.2.1, fun n hn => spec.2.2 n (covers n) ((certified _ _ _ _).mpr hn)⟩

def holdA : Policy := ⟨true, false⟩
def s0 : State := ⟨free, false, false⟩
def s1 : State := execute s0 .publish
def s2 : State := execute s1 (.erase bc)
def s3 : State := execute s2 .extend

theorem trace :
    History (machine holdA) s0 [(.record, .publish), (.safe, .erase bc), (.partner, .extend)] s3 := by
  have h0 : choose holdA s0 .record = some .publish := by decide
  have h1 : choose holdA s1 .safe = some (.erase bc) := by decide
  have h2 : choose holdA s2 .partner = some .extend := by decide
  exact .next (choiceSound h0).1 (.next (choiceSound h1).1 (.next (choiceSound h2).1 (.stop _)))

theorem requiredGrowth {t : State} {m : Move} (h : Step (machine holdA) s2 t .partner m) :
    m = .extend ∧ work s2 m = 1 := by
  cases h.result
  have good := (certified _ _ _ _).mpr h
  have blk : best (ok holdA s2 .partner) (work s2) internal = none := by decide
  have spec := optimal (ok holdA s2 .partner) (work s2) internal; rw [blk] at spec
  rcases List.mem_cons.mp (covers m) with rfl | mem
  · exact ⟨rfl, rfl⟩
  · exact False.elim (spec m mem good)

end Run
end Erasure

/-! ## 6. `Aleph.Models` — Deduplicated Conditional Witness Laboratories -/

namespace Models

/-! ### 6a. `Woland` — Readings, History, Quiescence, Integer Repair, Depth Certs -/
namespace Woland

inductive Glyph where | gA | gB deriving DecidableEq, Repr
abbrev Expr := List Glyph

def occOf {α : Type} [DecidableEq α] (g : α) : List α → Nat
  | [] => 0 | a :: t => (if a = g then 1 else 0) + occOf g t

def subL {α : Type} (x y : List α) : Prop := ∀ a, a ∈ x → a ∈ y

structure Reading (α : Type) where rel : List α → List α → Prop
def Reading.reflR {α : Type} (R : Reading α) : Prop := ∀ x, R.rel x x
def Reading.symmR {α : Type} (R : Reading α) : Prop := ∀ ⦃x y⦄, R.rel x y → R.rel y x
def Reading.transR {α : Type} (R : Reading α) : Prop := ∀ ⦃x y z⦄, R.rel x y → R.rel y z → R.rel x z
def Reading.distinctive {α : Type} (R : Reading α) : Prop := ∀ a b : α, R.rel [a] [b] → a = b
def Reading.frameSep {α : Type} (R : Reading α) : Prop := ∀ x : List α, x ≠ [] → ¬ R.rel [] x
def Reading.multResp {α : Type} [DecidableEq α] (R : Reading α) : Prop :=
  ∀ (g : α) (x y : List α), R.rel x y → occOf g x = occOf g y

def faithful {α : Type} : Reading α := ⟨fun x y => x = y⟩
def multisetR {α : Type} [DecidableEq α] : Reading α := ⟨fun x y => ∀ g, occOf g x = occOf g y⟩
def setR {α : Type} : Reading α := ⟨fun x y => subL x y ∧ subL y x⟩
def MinimalDiscipline {α : Type} (R : Reading α) : Prop :=
  R.reflR ∧ R.symmR ∧ R.transR ∧ R.distinctive ∧ R.frameSep

def rep {α : Type} (a : α) : Nat → List α | 0 => [] | n + 1 => a :: rep a n

theorem rep_inj {α : Type} (a : α) : ∀ n m, rep a n = rep a m → n = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | n + 1, m + 1, h => by injection h with _ hl; exact congrArg Nat.succ (rep_inj a n m hl)

theorem countingEmerges (n m : Nat) :
    (faithful : Reading Glyph).rel (rep .gA n) (rep .gA m) ↔ n = m :=
  ⟨fun h => by
     change rep Glyph.gA n = rep Glyph.gA m at h
     exact rep_inj Glyph.gA n m h,
   fun h => by subst h; rfl⟩

theorem mem_rep {α : Type} (a : α) : ∀ n z, z ∈ rep a n → z = a
  | 0, _, h => by cases h
  | n + 1, z, h => by
    rcases List.mem_cons.mp h with h | h
    · exact h
    · exact mem_rep a n z h

theorem countingCollapsesInSet (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (setR : Reading Glyph).rel (rep .gA n) (rep .gA m) := by
  have has : ∀ k, 1 ≤ k → Glyph.gA ∈ rep .gA k := fun k hk => by
    cases k with | zero => omega | succ _ => exact List.Mem.head _
  exact ⟨fun z hz => by rw [mem_rep .gA n z hz]; exact has m hm,
         fun z hz => by rw [mem_rep .gA m z hz]; exact has n hn⟩

theorem multiplicityUnderdetermined :
    ∃ R1 R2 : Reading Glyph, MinimalDiscipline R1 ∧ MinimalDiscipline R2 ∧
      ¬ R1.rel [.gA] [.gA, .gA] ∧ R2.rel [.gA] [.gA, .gA] := by
  let R1 : Reading Glyph := faithful
  let R2 : Reading Glyph := setR
  have hFaithful : MinimalDiscipline R1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro xs
      rfl
    · intro xs ys h
      exact h.symm
    · intro xs ys zs hxy hyz
      exact hxy.trans hyz
    · intro a b h
      change [a] = [b] at h
      exact (List.cons.inj h).1
    · intro xs hx h
      exact hx h.symm
  have hSet : MinimalDiscipline R2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro xs
      exact ⟨fun _ h => h, fun _ h => h⟩
    · intro xs ys h
      exact ⟨h.2, h.1⟩
    · intro xs ys zs hxy hyz
      exact ⟨fun a ha => hyz.1 a (hxy.1 a ha),
             fun a ha => hxy.2 a (hyz.2 a ha)⟩
    · intro a b h
      exact List.mem_singleton.mp (h.1 a (List.Mem.head _))
    · intro xs hx h
      cases xs with
      | nil => exact hx rfl
      | cons a _ =>
        have impossible : a ∈ ([] : List Glyph) := h.2 a (List.Mem.head _)
        simp at impossible
  have hFaithfulDiff : ¬ R1.rel [.gA] [.gA, .gA] := by
    simp [R1, faithful]
  have hSetSame : R2.rel [.gA] [.gA, .gA] := by
    simp [R2, setR, subL]
  exact ⟨R1, R2, hFaithful, hSet, hFaithfulDiff, hSetSame⟩

inductive Requirement where
  | reqSame : Expr → Expr → Requirement
  | reqDiff : Expr → Expr → Requirement
  | reqAbsent : Expr → Requirement
  deriving DecidableEq

inductive Event where
  | evAdmit : Expr → Event | evWithdraw : Expr → Event
  | evCompare : Expr → Expr → Event | evSame : Expr → Expr → Event
  | evRequire : Requirement → Event | evObstruct : Requirement → Event
  deriving DecidableEq

abbrev History := List Event

def stepA (x : Expr) (b : Bool) : Event → Bool
  | .evAdmit y => if y = x then true else b
  | .evWithdraw y => if y = x then false else b
  | _ => b

def avail (h : History) (x : Expr) : Bool := h.foldl (stepA x) false
def availP2 (h : History) (x : Expr) : Bool :=
  avail h x && !h.any (fun | .evWithdraw y => decide (y = x) | _ => false)

theorem policyUnderdetermined :
    avail [.evAdmit [], .evWithdraw [], .evAdmit []] [] = true ∧
    availP2 [.evAdmit [], .evWithdraw [], .evAdmit []] [] = false := by decide

def glyphCount (h : History) : Nat :=
  (if avail h [.gA] then 1 else 0) + (if avail h [.gB] then 1 else 0)

theorem S_not_monotone :
    ∃ h h' : History, (∃ es, h' = h ++ es) ∧ glyphCount h' < glyphCount h :=
  ⟨[.evAdmit [.gA]], [.evAdmit [.gA], .evWithdraw [.gA]], ⟨[.evWithdraw [.gA]], rfl⟩, by decide⟩

theorem twoGlyphsBoundDistinctSingles (R : Reading Glyph) (hR : R.reflR) :
    ∀ a b c : Glyph, ¬ (¬ R.rel [a] [b] ∧ ¬ R.rel [b] [c] ∧ ¬ R.rel [a] [c]) := by
  intro a b c ⟨h1, h2, h3⟩
  cases a <;> cases b <;> cases c <;> first | exact h1 (hR _) | exact h2 (hR _) | exact h3 (hR _)

/-- Exact integer replacement delta law (deduplicated from `AdditiveRepair`). -/
def aggregate {α : Type} (c : α → Int) : List α → Int
  | [] => 0 | x :: xs => c x + aggregate c xs

def replaceFirst {α : Type} [DecidableEq α] (old fresh : α) : List α → List α
  | [] => [] | x :: xs => if x = old then fresh :: xs else x :: replaceFirst old fresh xs

theorem aggregate_replaceFirst {α : Type} [DecidableEq α] (c : α → Int) (old fresh : α) :
    ∀ st, old ∈ st → aggregate c (replaceFirst old fresh st) = aggregate c st + (c fresh - c old)
  | [], h => by cases h
  | hd :: tl, h => by
    by_cases e : hd = old
    · subst e; simp [replaceFirst, aggregate]; omega
    · simp only [replaceFirst, e, ↓reduceIte, aggregate]
      rcases List.mem_cons.mp h with rfl | htl
      · exact (e rfl).elim
      · rw [aggregate_replaceFirst c old fresh tl htl]; omega

/-- Graded depth certificates (from `GradedFactorization`). -/
structure DepthReport (X R : Type) where
  report : AlephCore.Kernel.Report X R
  depth : Nat
structure DepthCert (X R Q : Type) where
  base : DepthReport X R
  need : AlephCore.Kernel.Demand X Q
  a : X
  b : X
  obstructs : AlephCore.Kernel.O base.report need a b

theorem depthCert_blocks_factors {X R Q : Type} (c : DepthCert X R Q) :
    ¬ AlephCore.Kernel.Factors c.base.report c.need :=
  AlephCore.Kernel.O_blocks_factors c.obstructs

end Woland

/-! ### 6b. `Genesis` — Dependency Withdrawal, Renewal & Reachability -/
namespace Genesis

structure Dependency where requires : Nat → List Nat
def root (D : Dependency) (x : Nat) : Prop := D.requires x = []
def sampleDep : Dependency := ⟨fun n => if n = 1 then [0] else []⟩

inductive SupportedWithout (D : Dependency) (W : List Nat) : Nat → Prop where
  | base (x : Nat) : root D x → x ∉ W → SupportedWithout D W x
  | step (x : Nat) : x ∉ W → (∀ y ∈ D.requires x, SupportedWithout D W y) → SupportedWithout D W x

theorem dependent_lost_independent_survives :
    ¬ SupportedWithout sampleDep [0] 1 ∧ SupportedWithout sampleDep [0] 2 := by
  have h0 : ¬ SupportedWithout sampleDep [0] 0 := by
    intro h; cases h with | base _ _ hn => simp at hn | step _ hn _ => simp at hn
  refine ⟨fun h => ?_, SupportedWithout.base 2 (by simp [root, sampleDep]) (by simp)⟩
  cases h with
  | base _ hr _ => simp [root, sampleDep] at hr
  | step _ _ hd => exact h0 (hd 0 (by simp [sampleDep]))

def iterateStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x | n + 1, x => f (iterateStep f n x)

theorem successor_iterate_eq_add (n k : Nat) : iterateStep Nat.succ k n = n + k := by
  induction k with | zero => rfl | succ k ih => simp [iterateStep, ih, Nat.add_assoc]

theorem successor_growth_necessary :
    (∀ n k : Nat, n < iterateStep Nat.succ (k + 1) n) ∧
    (∀ n b : Nat, ∃ k : Nat, b < iterateStep Nat.succ k n) :=
  ⟨fun n k => by rw [successor_iterate_eq_add]; omega,
   fun n b => ⟨b + 1, by rw [successor_iterate_eq_add]; omega⟩⟩

structure GrowthSystem where
  State : Type
  step : State → State
  realizes : State → Nat → Prop
def Unbounded (G : GrowthSystem) : Prop := ∀ n, ∃ s, G.realizes s n
def AntiSaturated (G : GrowthSystem) : Prop := ¬ ∃ s, ∀ n, G.realizes s n
def emptyGrowth : GrowthSystem := ⟨Empty, Empty.elim, fun _ _ => False⟩

theorem antiSaturation_not_unbounded : AntiSaturated emptyGrowth ∧ ¬ Unbounded emptyGrowth := by
  constructor
  · intro h
    rcases h with ⟨s, _⟩
    cases s
  · intro h
    obtain ⟨s, _⟩ := h 0
    cases s

inductive StrayCarrier where | zero | succ : StrayCarrier → StrayCarrier | stray
inductive ReachableStray : StrayCarrier → Prop where
  | zero : ReachableStray .zero
  | succ {n : StrayCarrier} : ReachableStray n → ReachableStray (.succ n)

theorem stray_not_reachable : ¬ ReachableStray .stray := fun h => by cases h

end Genesis

/-! ### 6c. `WordModel` — Class-Relative Obstruction & Additive Cost -/
namespace WordModel

inductive Glyph where | a | b deriving DecidableEq, Repr
abbrev Stage := List Glyph
def Extends (s t : Stage) : Prop := ∃ u, t = s ++ u
def totalCost : List Nat → Nat | [] => 0 | k :: ks => k + totalCost ks

inductive Reach (R : Stage → Stage → Prop) : Stage → Stage → Prop where
  | refl (s : Stage) : Reach R s s
  | step {s t u : Stage} : R s t → Reach R t u → Reach R s u

def Obstructed (R : Stage → Stage → Prop) (req : Stage → Prop) (s : Stage) : Prop :=
  ∀ t, Reach R s t → ¬ req t

theorem reach_extends_length {s t : Stage} (h : Reach Extends s t) : s.length ≤ t.length := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hst _ ih => rcases hst with ⟨u, rfl⟩; exact Nat.le_trans (by simp) ih

def lengthZero (s : Stage) : Prop := s.length = 0
def Withdraw (_s t : Stage) : Prop := t = []

theorem obstruction_is_class_relative :
    Obstructed Extends lengthZero [.a] ∧ ¬ Obstructed Withdraw lengthZero [.a] := by
  refine ⟨fun t hr hz => ?_, fun h => h [] (.step rfl (.refl [])) rfl⟩
  have := reach_extends_length hr; unfold lengthZero at hz; simp at this; omega

def lengthView (s : Stage) : Nat := s.length
def containsB (s : Stage) : Bool := s.any (· == .b)

theorem lengthView_obstructs_containsB : AlephCore.Kernel.O lengthView containsB [.a] [.b] :=
  ⟨rfl, by decide⟩

end WordModel

/-! ### 6d. `Cosmos` — Tolerance, Parity Memory, Triangle Potential & Repair -/
namespace Cosmos

inductive Mark where | lo | hi deriving DecidableEq
def dif : Mark → Mark → Bool | .lo, .lo | .hi, .hi => false | _, _ => true
theorem dif_irrefl (a : Mark) : dif a a = false := by cases a <;> rfl

def near (x y : Nat) : Bool := (x - y).ble 1 && (y - x).ble 1
def D (x y : Nat) : Bool := !near x y
theorem g3_not_transitive : D 10 11 = false ∧ D 11 12 = false ∧ D 10 12 = true := by decide

def contentOnly (x : Nat × Bool) : Bool := x.2
def scopeOf (x : Nat × Bool) : Nat := x.1
theorem scope_obstruction : AlephCore.Kernel.O contentOnly scopeOf (0, false) (1, false) :=
  ⟨rfl, by decide⟩

abbrev MemoryHistory := List Bool × Nat
def xorParity (xs : List Bool) : Bool := xs.foldl Bool.xor false
def memoryReport (x : MemoryHistory) : List Bool × Bool :=
  (x.1.take x.2 ++ x.1.drop (x.2 + 1), xorParity x.1)
def memoryA : MemoryHistory := ([false, true, true], 0)
def memoryB : MemoryHistory := ([true, false, true], 1)

theorem memory_obstruction : AlephCore.Kernel.O memoryReport Prod.fst memoryA memoryB :=
  ⟨rfl, by decide⟩

structure TowerReport where
  level : Nat
  quotes : List Nat
def wellFormed (cap : Nat) (r : TowerReport) : Prop :=
  r.level < cap ∧ ∀ q ∈ r.quotes, q < r.level

theorem wellFormed_forbids_self_quote (cap : Nat) (r : TowerReport) (h : wellFormed cap r) :
    r.level ∉ r.quotes := fun hm => Nat.lt_irrefl r.level (h.2 r.level hm)

theorem triangle_no_vertex_potential :
    ¬ ∃ a b c : Bool, Bool.xor a b = true ∧ Bool.xor b c = true ∧ Bool.xor c a = true := by
  rintro ⟨a, b, c, h⟩; cases a <;> cases b <;> cases c <;> simp [Bool.xor] at h

def silentReport (_ : Bool) : Bool := false
theorem silent_obstruction : AlephCore.Kernel.O silentReport (id : Bool → Bool) false true :=
  ⟨rfl, by decide⟩

structure RepairProblem (P : Type) where
  admissible : P → Prop
  resolves : P → Prop
  preserves : P → Prop
  cost : P → Nat
structure MinimumRepair {P : Type} (prob : RepairProblem P) where
  target : P
  allowed : prob.admissible target
  resolved : prob.resolves target
  retained : prob.preserves target
  minimal : ∀ p, prob.admissible p → prob.resolves p → prob.preserves p → prob.cost target ≤ prob.cost p

theorem no_cheaper_lawful_repair {P : Type} (prob : RepairProblem P) (c : MinimumRepair prob)
    (p : P) (ha : prob.admissible p) (hr : prob.resolves p) (hp : prob.preserves p) :
    ¬ prob.cost p < prob.cost c.target := Nat.not_lt.mpr (c.minimal p ha hr hp)

end Cosmos

/-! ### 6e. `Auth` — Authorization Incompleteness Core -/
namespace Auth

def FactorsThrough {P R : Type} (report : P → R) (valid : P → Bool) (auth : R → Bool) : Prop :=
  ∀ p, auth (report p) = valid p
def Adequate {P R : Type} (report : P → R) (valid : P → Bool) : Prop :=
  AlephCore.Kernel.FiberConstant report valid

structure Packet where semanticBit : Bool
def selfReceipt (_ : Packet) : Unit := ()
def toyValid (p : Packet) : Bool := p.semanticBit

theorem self_receipt_blocks_authorization :
    ¬ ∃ auth : Unit → Bool, FactorsThrough selfReceipt toyValid auth :=
  AlephCore.Kernel.O_blocks_factors (a := ⟨false⟩) (b := ⟨true⟩) ⟨rfl, by decide⟩

theorem complete_receipt_decides_toy_contract : FactorsThrough toyValid toyValid id :=
  fun _ => rfl

end Auth

/-! ### 6f. `Criteria` — Criterion Lattice & Finite Nested Attainment -/
namespace Criteria

universe u v
def Refines {R : Type u} {A : Type v} (judge : A → R → Prop) (s w : A) : Prop :=
  ∀ r, judge s r → judge w r
def infC {R : Type u} {I : Type v} (P : I → R → Prop) (r : R) : Prop := ∀ i, P i r
def supC {R : Type u} {I : Type v} (P : I → R → Prop) (r : R) : Prop := ∃ i, P i r
def Attainable {R : Type u} (terms P : R → Prop) : Prop := ∃ r, terms r ∧ P r

theorem refines_of_succ {R : Type u} {P : Nat → R → Prop}
    (step : ∀ n, Refines P (n + 1) n) {m n : Nat} (hmn : m ≤ n) : Refines P n m := by
  induction hmn with
  | refl => exact fun _ h => h
  | step _ ih => exact fun r h => ih r (step _ r h)

theorem finite_nested_attains_inf {R : Type u} (cs : List R) {P : Nat → R → Prop}
    (step : ∀ n, Refines P (n + 1) n) (stage : ∀ n, Attainable (· ∈ cs) (P n)) :
    Attainable (· ∈ cs) (infC P) := by
  classical
  apply Classical.byContradiction; intro absent
  have ev : ∀ x ∈ cs, ∃ n, ¬ P n x := fun x hx =>
    Classical.not_forall.mp fun hall => absent ⟨x, hx, hall⟩
  have unif : ∀ xs : List R, (∀ x ∈ xs, ∃ n, ¬ P n x) → ∃ n, ∀ x ∈ xs, ¬ P n x := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨0, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro bad
      obtain ⟨m, hm⟩ := bad x (List.Mem.head _)
      obtain ⟨n, hn⟩ := ih fun y hy => bad y (List.Mem.tail _ hy)
      refine ⟨max m n, fun y hy hP => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hm (refines_of_succ step (Nat.le_max_left m n) y hP)
      · exact hn y hy (refines_of_succ step (Nat.le_max_right m n) y hP)
  obtain ⟨n, hn⟩ := unif cs ev
  obtain ⟨x, hx, hP⟩ := stage n
  exact hn x hx hP

end Criteria
end Models

/-! ## 7. `Aleph.Finite` — Executable Combinatorial & Model Replay -/

namespace Finite

def cells (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).flatMap fun b => (List.range (b + 1)).reverse.map fun a => (a, b)

def extensions (n : Nat) (marked : Bool) : Nat := Id.run do
  let q := (cells n).filter fun i => i.1 > 0
  let pred := q.zipIdx.map fun (y, k) =>
    (2 ^ k, q.zipIdx.foldl (fun s (x, j) =>
      if x != y && y.1 ≤ x.1 && x.2 ≤ y.2 then s + 2 ^ j else s) (0 : Nat))
  let mut layer : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert (if marked then 1 else 0) 1
  for _ in [:q.length - (if marked then 1 else 0)] do
    let mut next : Std.HashMap Nat Nat := ∅
    for (mask, v) in layer do
      for (bit, need) in pred do
        if mask &&& bit == 0 && mask &&& need == need then
          let m := mask + bit
          next := next.insert m (next.getD m 0 + v)
    layer := next
  return layer.getD (2 ^ q.length - 1) 0

def atCell (n : Nat) (t : Array Nat) (a b : Nat) : Nat := t[a * (n + 1) + b]!

def ek (n : Nat) (t : Array Nat) : Bool := Id.run do
  let l := atCell n t
  for x in [:n + 1] do
    for u in [:n + 1] do
      for v in [u:n + 1] do
        if l u v > l (l x u) (l x v) then return false
  return true

inductive Mode where | all | closed | unit | both | upper | base deriving BEq

def count (n : Nat) (mode : Mode) : List (Nat × Nat) → Array Nat → Nat
  | [], t => if mode == .all || mode == .unit || mode == .base || ek n t then 1 else 0
  | (a, b) :: rest, t =>
    let l := atCell n t
    let lo := if a == b then 1 else max (l (a + 1) b) (l a (b - 1))
    let hi := if mode == .base then max 1 b else n
    (List.range (hi + 1 - lo)).foldl (fun s i =>
      let v := lo + i
      if (a == 1 && mode != .all && mode != .closed && v != b) ||
         (a == 0 && mode == .upper && v != n) then s
      else s + count n mode rest (t.set! (a * (n + 1) + b) v)) 0

def tables (n : Nat) (m : Mode) : Nat := count n m (cells n) (Array.replicate ((n + 1) ^ 2) 0)

def partitions (n : Nat) : Nat := Id.run do
  let mut good := 0
  for mask in [:2 ^ (n * (n - 1) / 2)] do
    let edge := fun (i j : Nat) =>
      let b := max i j
      i != j && mask.testBit (b * (b - 1) / 2 + min i j)
    let xs := List.range n
    if xs.all fun i => xs.all fun j => edge i j || xs.all fun k => edge i k == edge j k then
      good := good + 1
  return good

def cosmosChecks : List (String × Bool) := [
  ("irreflexive mark difference", Models.Cosmos.dif .lo .lo == false),
  ("tolerance is not transitive", (!Models.Cosmos.D 10 11) && (!Models.Cosmos.D 11 12) && Models.Cosmos.D 10 12),
  ("clean-parity memory collision", decide (Models.Cosmos.memoryReport Models.Cosmos.memoryA = Models.Cosmos.memoryReport Models.Cosmos.memoryB)),
  ("distinct memory originals", decide (Models.Cosmos.memoryA.1 ≠ Models.Cosmos.memoryB.1)),
  ("readmission vs permanent withdrawal",
    Models.Woland.avail [.evAdmit [], .evWithdraw [], .evAdmit []] [] &&
    !Models.Woland.availP2 [.evAdmit [], .evWithdraw [], .evAdmit []] []),
  ("withdrawal shrinks inventory", decide (Models.Woland.glyphCount [.evAdmit [.gA], .evWithdraw [.gA]] = 0))
]

theorem cosmosChecks_pass : cosmosChecks.all (fun r => r.2) = true := by decide

def check (s : String) (got expected : List Nat) : IO Unit := do
  unless got == expected do throw (IO.userError s!"{s}: {got} ≠ {expected}")
  IO.println s!"PASS {s}: {got}"

-- Q07. Cross-multiply so that truncating division cannot hide an error.
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def staircase (n e k : Nat) : Bool :=
  let m := n * (n+1) / 2
  let hook := (List.range n).foldl (fun p i => p * (2*i+1)^(n-i)) 1
  let marked := (List.range (n-1)).foldl (fun p i => p * (2*i+3)) 1
  let denom := (List.range (n-1)).foldl (fun p i => p * (2*i+2)) 1
  e * hook == fact m && k * m * denom == e * marked

def replay : IO Unit := do
  let ns := fun n => (List.range n).map Nat.succ
  let seq := fun n m => (ns n).map fun i => tables i m
  check "all" (seq 3 .all) [1, 14, 594]
  check "EK" (seq 3 .closed) [1, 4, 20]
  check "unit" (seq 3 .unit) [1, 6, 99]
  check "unit EK" (seq 4 .both) [1, 2, 3, 11]
  check "upper" (seq 5 .upper) [1, 1, 2, 9, 76]
  check "base unit" (seq 5 .base) [1, 2, 11, 170, 7429]
  check "partitions (Bell)" ((ns 6).map partitions) [1, 2, 5, 15, 52, 203]
  let counts := (ns 8).map fun n => (n, extensions n false, extensions n true)
  check "extensions" (counts.map fun row => row.2.1)
    [1, 2, 16, 768, 292864, 1100742656, 48608795688960, 29258366996258488320]
  check "K-first" (counts.map fun row => row.2.2)
    [1, 1, 5, 168, 48048, 141892608, 5091106775040, 2553678271768166400]
  for (n, e, k) in counts do
    unless staircase n e k do throw (IO.userError s!"staircase mismatch at {n}")
  IO.println "PASS staircase and K-first identities through n = 8"
  for (label, ok) in cosmosChecks do
    unless ok do throw (IO.userError s!"FAIL {label}")
    IO.println s!"PASS {label}"

end Finite
end Aleph

/-! ## Axiom census (named subset; see header Terms) -/

#print axioms Aleph.Algebra.transport
