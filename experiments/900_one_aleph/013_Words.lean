namespace OneAleph.Words
variable {X : Type} (L F : X → X)

theorem inject (h : ∀ x, F (L x) = x) {x y} (e : L x = L y) : x = y :=
  (h x).symm.trans ((congrArg F e).trans (h y))

theorem invert (h : ∀ x, F (L x) = x) (i : ∀ a b, F a = F b → a = b) :
    ∀ y, L (F y) = y := fun y => i _ _ (h (F y))

theorem loss (h : ∀ x, F (L x) = x) (a : X) (g : ∀ x, L x ≠ a) :
    ∃ b, b ≠ a ∧ F b = F a := ⟨_,g _,h _⟩

def iter (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (iter f x n)

theorem infiniteOrbit (h : ∀ x, F (L x) = x) (a : X) (g : ∀ x, L x ≠ a)
    (m n : Nat) (e : iter L a m = iter L a n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (g _ e.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact (g _ e).elim
    | succ n => exact congrArg Nat.succ (ih n (inject L F h e))

inductive Op where | up | down
open Op
def eval : List Op → X → X
  | [],x => x
  | up :: w,x => L (eval w x)
  | down :: w,x => F (eval w x)

abbrev NF := Nat × Nat
def push : Op → NF → NF
  | up,(m,n) => (m+1,n)
  | down,(0,n) => (0,n+1)
  | down,(m+1,n) => (m,n)

def norm (w : List Op) := w.foldr push (0,0)
def read (x : X) (p : NF) := iter L (iter F x p.2) p.1

theorem sound (h : ∀ x, F (L x) = x) (w : List Op) (x : X) :
    eval L F w x = read L F x (norm w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change eval L F (a :: w) x = read L F x (push a (norm w))
    cases a with
    | up => exact congrArg L ih
    | down =>
      rw [eval,ih]
      obtain ⟨m,n⟩ := norm w
      cases m with
      | zero => rfl
      | succ m => exact h _

theorem freeEval (w : List Op) :
    eval (push up) (push down) w (0,0) = norm w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact congrArg _ ih

theorem allModels (u v : List Op) :
    norm u = norm v ↔ ∀ (Y : Type) (l f : Y → Y), (∀ x, f (l x) = x) →
      ∀ x, eval l f u x = eval l f v x := by
  constructor
  · intro e Y l f h x
    rw [sound l f h,sound l f h,e]
  · intro h
    exact (freeEval u).symm.trans
      ((h NF (push up) (push down) (fun _ => rfl) (0,0)).trans (freeEval v))

theorem noCoarsest (q : Bool × NF → X)
    (identity : ∀ i j : Bool × NF, i.1 = j.1 → q i = q j)
    (swap : ∀ i j : Bool × NF,
      (i.1 ^^ decide ((i.2.1+i.2.2)%2 = 1)) =
      (j.1 ^^ decide ((j.2.1+j.2.2)%2 = 1)) → q i = q j) :
    q (false,0,0) = q (true,0,0) :=
  (identity (false,0,0) (false,1,0) rfl).trans (swap (false,1,0) (true,0,0) rfl)

inductive Term (X : Type) where
  | left | right | lit (x : X) | lift (t : Term X) | forget (t : Term X)

def value (x y : X) : Term X → X
  | .left => x
  | .right => y
  | .lit z => z
  | .lift t => L (value x y t)
  | .forget t => F (value x y t)

theorem unary (t : Term X) :
    (∀ x y z, value L F x y t = value L F x z t) ∨
    (∀ x y z, value L F y x t = value L F z x t) := by
  induction t with
  | left | lit => exact .inl fun _ _ _ => rfl
  | right => exact .inr fun _ _ _ => rfl
  | lift _ ih => exact ih.imp (fun h x y z => congrArg L (h x y z)) (fun h x y z => congrArg L (h x y z))
  | forget _ ih => exact ih.imp (fun h x y z => congrArg F (h x y z)) (fun h x y z => congrArg F (h x y z))

theorem noPair (t : Term X) (a b : X) (d : a ≠ b)
    (inj : ∀ x y u v, value L F x y t = value L F u v t → x = u ∧ y = v) : False := by
  cases unary L F t with
  | inl h => exact d (inj _ _ _ _ (h a a b)).2
  | inr h => exact d (inj _ _ _ _ (h a a b)).1

#print axioms inject
#print axioms invert
#print axioms loss
#print axioms infiniteOrbit
#print axioms sound
#print axioms freeEval
#print axioms allModels
#print axioms noCoarsest
#print axioms unary
#print axioms noPair
end OneAleph.Words
