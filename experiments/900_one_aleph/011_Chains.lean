namespace OneAleph.Chains
variable {X C I : Type}

def Edge (r : X → X → Prop) (q : X → C) (c d : C) :=
  ∃ x y, r x y ∧ q x = c ∧ q y = d

inductive Path (e : C → C → Prop) : C → C → Prop where
  | stay (x) : Path e x x
  | step {x y z} : Path e x y → e y z → Path e x z

theorem trans {e : C → C → Prop} {x y z : C} (p : Path e x y) (h : Path e y z) :
    Path e x z := by
  induction h with
  | stay => exact p
  | step _ a ih => exact .step ih a

theorem least (e s : C → C → Prop) (ref : ∀ c, s c c)
    (tr : ∀ x y z, s x y → s y z → s x z) (sub : ∀ x y, e x y → s x y)
    {x y} (p : Path e x y) : s x y := by
  induction p with
  | stay => exact ref _
  | step _ a ih => exact tr _ _ _ ih (sub _ _ a)

theorem antisymm (r : X → X → Prop) (q : X → C) (f : C → I → Nat)
    (sep : ∀ c d, (∀ i, f c i = f d i) → c = d)
    (mono : ∀ x y, r x y → ∀ i, f (q x) i ≤ f (q y) i)
    (c d : C) (a : Path (Edge r q) c d) (b : Path (Edge r q) d c) : c = d := by
  apply sep
  intro i
  have h : ∀ u v, Edge r q u v → f u i ≤ f v i := by
    rintro _ _ ⟨x,y,t,rfl,rfl⟩
    exact mono x y t i
  have m := @least C (Edge r q) (fun u v => f u i ≤ f v i)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans) h
  exact Nat.le_antisymm (m a) (m b)

inductive Cell where
  | a00 | a11 | a01 | a22 | a12 | a02
open Cell
def endpoints : Cell → Nat × Nat
  | a00 => (0,0) | a11 => (1,1) | a01 => (0,1)
  | a22 => (2,2) | a12 => (1,2) | a02 => (0,2)
def inside (x y : Cell) :=
  (endpoints y).1 ≤ (endpoints x).1 ∧ (endpoints x).2 ≤ (endpoints y).2
def rank : Cell → Nat
  | a00 => 1 | a12 => 3 | a02 => 4 | _ => 2

theorem monotone : ∀ x y, inside x y → rank x ≤ rank y := by
  intro x y
  cases x <;> cases y <;> unfold inside <;> decide

theorem broken : Edge inside rank 1 2 ∧ Edge inside rank 2 3 ∧ ¬ Edge inside rank 1 3 := by
  refine ⟨⟨a00,a01,by unfold inside; decide,rfl,rfl⟩,
    ⟨a22,a12,by unfold inside; decide,rfl,rfl⟩,?_⟩
  rintro ⟨x,y,h,hx,hy⟩
  cases x <;> cases y <;> simp [rank,inside,endpoints] at *

abbrev Table := Nat → Nat → Nat
def code (a b : Nat) := (max 1 a, max 1 b)
def lengthCode (a b : Nat) := max 1 b + 1 - max 1 a

theorem pair (a b c d : Nat) (h : a ≤ b) (g : c ≤ d) :
    code a b = code c d ↔ max 1 b = max 1 d ∧ lengthCode a b = lengthCode c d := by
  simp only [code, Prod.mk.injEq, lengthCode]
  omega

structure Law (n : Nat) (L : Table) : Prop where
  below : ∀ a b, a ≤ n → b < a → L a b = 0
  positive : ∀ a b, a ≤ b → b ≤ n → 1 ≤ L a b
  bound : ∀ a b, a ≤ b → b ≤ n → L a b ≤ n
  mono : ∀ a b c d, c ≤ a → a ≤ b → b ≤ d → d ≤ n → L a b ≤ L c d

def UnitRow (n : Nat) (L : Table) := ∀ b, 1 ≤ b → b ≤ n → L 1 b = b
def Base (n : Nat) (L : Table) := ∀ a b, a ≤ b → b ≤ n → L a b ≤ max 1 b
def EK (n : Nat) (L : Table) :=
  ∀ x u v, x ≤ n → u ≤ v → v ≤ n → L u v ≤ L (L x u) (L x v)
def Faithful (n : Nat) (L : Table) :=
  ∀ a b c d, a ≤ b → b ≤ n → c ≤ d → d ≤ n →
    (L a b = L c d ↔ code a b = code c d)

variable {n : Nat} {L : Table}

theorem forced (law : Law n L) (unit : UnitRow n L) (base : Base n L)
    (a b : Nat) (ab : a ≤ b) (bn : b ≤ n) (ha : a ≤ 1) :
    L a b = max 1 b := by
  have p := law.positive a b ab bn
  have t := base a b ab bn
  by_cases e : b = 0
  · omega
  have u := unit b (by omega) bn
  have m := law.mono 1 b a b ha (by omega) (by omega) bn
  omega

theorem oldBound (law : Law n L) (ek : EK n L) (a b : Nat)
    (ab : a ≤ b) (bn : b < n) : L a b ≤ L 0 0 := by
  have h := ek n a b (by omega) ab (by omega)
  rw [law.below n a (by omega) (by omega),law.below n b (by omega) bn] at h
  exact h

theorem row (law : Law n L) (ek : EK n L) (b : Nat) (bn : b < n) :
    L 0 b = L 0 0 :=
  Nat.le_antisymm (oldBound law ek 0 b (by omega) bn)
    (law.mono 0 0 0 b (by omega) (by omega) (by omega) (by omega))

theorem obstruction (law : Law n L) (ek : EK n L) (hn : 3 ≤ n) :
    ¬ Faithful 2 L := by
  intro f
  have a := oldBound law ek 1 2 (by decide) hn
  have b := law.mono 1 1 1 2 (by decide) (by decide) (by decide) (by omega)
  have c := (f 0 0 1 1 (by decide) (by decide) (by decide) (by decide)).mpr rfl
  have d := (f 1 1 1 2 (by decide) (by decide) (by decide) (by decide)).mp (by omega)
  exact absurd d (by decide)

theorem unitObstruction (law : Law n L) (unit : UnitRow n L) (hn : 2 ≤ n) :
    ¬ Faithful 2 L := by
  intro f
  have h := law.positive 2 2 (by decide) hn
  have m := law.mono 2 2 1 2 (by decide) (by decide) (by decide) hn
  have u := unit 2 (by decide) hn
  have v := unit 1 (by decide) (by omega)
  have a : L 2 2 ≠ L 1 1 := fun e => absurd
    ((f 2 2 1 1 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have b : L 2 2 ≠ L 1 2 := fun e => absurd
    ((f 2 2 1 2 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  omega

theorem noThree {M : Table} (law : Law n L) (big : Law (n+2) M)
    (ek : EK (n+2) M) (unit : UnitRow (n+2) M) (same : L 0 0 = M 0 0) : False := by
  have a := law.bound 0 0 (by omega) (by omega)
  have b := oldBound big ek 1 (n+1) (by omega) (by omega)
  have c := unit (n+1) (by omega) (by omega)
  omega

theorem baseDichotomy (law : Law n L) (base : Base n L) (ek : EK n L) :
    ∀ a b, a ≤ b → b ≤ n → L a b = if b = n ∧ 1 < L 0 n then n else 1 := by
  have low := base 0 0 (by omega) (by omega)
  intro a b ab bn
  have p := law.positive a b ab bn
  have m := law.mono a b 0 n (by omega) ab bn (by omega)
  split
  · rename_i h
    have t := ek n 0 n (by omega) (by omega) (by omega)
    have u := law.positive 0 n (by omega) (by omega)
    have v := law.bound n n (by omega) (by omega)
    have s : L n n = n := by
      by_cases he : L n n = n
      · exact he
      rw [law.below n 0 (by omega) (by omega)] at t
      have w := oldBound law ek 0 (L n n) (by omega) (by omega)
      omega
    have w := law.mono n n a b (by omega) (by omega) (by omega) bn
    have k := law.bound a b ab bn
    omega
  · rename_i h
    by_cases e : b = n
    · omega
    have w := oldBound law ek a b ab (by omega)
    omega

#print axioms trans
#print axioms least
#print axioms antisymm
#print axioms monotone
#print axioms broken
#print axioms pair
#print axioms forced
#print axioms oldBound
#print axioms row
#print axioms obstruction
#print axioms unitObstruction
#print axioms noThree
#print axioms baseDichotomy

def right (a b : Nat) := if a ≤ b then max 1 b else 0
def width (a b : Nat) := if a ≤ b then lengthCode a b else 0
def Family (n : Nat) (t : Table) := Law n t ∧ UnitRow n t ∧ Base n t

theorem rightMember (hn : 1 ≤ n) : Family n right := by
  refine ⟨⟨?_,?_,?_,?_⟩,fun _ _ _ => ?_,fun _ _ _ _ => ?_⟩ <;> intros <;> unfold right <;> split <;> (try split) <;> omega

theorem widthMember (hn : 1 ≤ n) : Family n width := by
  refine ⟨⟨?_,?_,?_,?_⟩,fun _ _ _ => ?_,fun _ _ _ _ => ?_⟩ <;> intros <;> simp only [width,lengthCode] <;>
    split <;> (try split) <;> omega

theorem normal (g : Family n L) (a b : Nat) (ab : a ≤ b) (bn : b ≤ n) (hn : 1 ≤ n) :
    L a b = L (max 1 a) (max 1 b) := by
  by_cases h : a ≤ 1
  · rw [forced g.1 g.2.1 g.2.2 a b ab bn h, Nat.max_eq_left h]
    exact (g.2.1 _ (by omega) (by omega)).symm
  · rw [Nat.max_eq_right (by omega : 1 ≤ a), Nat.max_eq_right (by omega : 1 ≤ b)]

theorem commonKernel (hn : 1 ≤ n) (a b c d : Nat)
    (ab : a ≤ b) (bn : b ≤ n) (cd : c ≤ d) (dn : d ≤ n) :
    (∀ t, Family n t → t a b = t c d) ↔ code a b = code c d := by
  constructor
  · intro h
    have x := h right (rightMember hn)
    have y := h width (widthMember hn)
    simp only [right,width,ab,cd,if_true] at x y
    exact (pair a b c d ab cd).mpr ⟨x,y⟩
  · intro e t g
    rw [normal g a b ab bn hn,normal g c d cd dn hn]
    exact congrArg (fun p => t p.1 p.2) e

theorem baseObstruction (law : Law n L) (base : Base n L) (hn : 2 ≤ n) :
    ¬ Faithful 2 L := by
  intro f
  have b : ∀ i, i ≤ 2 → L i 2 = 1 ∨ L i 2 = 2 := by
    intro i h
    have p := law.positive i 2 h hn
    have q := base i 2 h hn
    omega
  have p := law.positive 0 0 (by decide) (by omega)
  have q := base 0 0 (by decide) (by omega)
  have x : L 1 2 ≠ L 0 0 := fun e => absurd
    ((f 1 2 0 0 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have y : L 2 2 ≠ L 0 0 := fun e => absurd
    ((f 2 2 0 0 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have z : L 1 2 ≠ L 2 2 := fun e => absurd
    ((f 1 2 2 2 (by decide) (by decide) (by decide) (by decide)).mp e) (by decide)
  have h := b 1 (by decide)
  have j := b 2 (by decide)
  omega

#print axioms rightMember
#print axioms widthMember
#print axioms normal
#print axioms commonKernel
#print axioms baseObstruction
end OneAleph.Chains
