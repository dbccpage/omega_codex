namespace OneAleph

theorem sharing {α : Type} (r : α → α → Bool) :
    (∀ x y z, r x z = true → r x y = true ∨ r y z = true) ↔
    (∀ x y z, r x y = false → r y z = false → r x z = false) := by
  constructor
  · intro h x y z hxy hyz
    cases hxz : r x z with
    | false => rfl
    | true =>
      cases h x y z hxz with
      | inl h' => exact Bool.noConfusion (hxy.symm.trans h')
      | inr h' => exact Bool.noConfusion (hyz.symm.trans h')
  · intro h x y z hxz
    cases hxy : r x y with
    | true => exact Or.inl rfl
    | false =>
      cases hyz : r y z with
      | true => exact Or.inr rfl
      | false => exact Bool.noConfusion ((h x y z hxy hyz).symm.trans hxz)

theorem collapse (L : Nat → Nat → Nat) (u v x : Nat)
    (left : L x u = 0) (right : L x v = 0)
    (ek : L u v ≤ L (L x u) (L x v))
    (rev : L 0 0 ≤ L u v) : L u v = L 0 0 := by
  rw [left, right] at ek
  exact Nat.le_antisymm ek rev

theorem twoReports {X P Q : Type} (p : X → P) (q : X → Q)
    (x y : X) (hp : p x = p y) (hq : q x ≠ q y) :
    ¬ ∃ d : P → Q, ∀ a, d (p a) = q a := by
  intro ⟨d, h⟩
  exact hq ((h x).symm.trans ((congrArg d hp).trans (h y)))

#print axioms sharing
#print axioms collapse
#print axioms twoReports


def T (a b c : Bool) := (a ^^ b) == c

theorem wire (a b c d : Bool) :
    (∃ t, T a b t = true ∧ T c d t = true) ↔ (a ^^ b) = (c ^^ d) := by
  simp [T]
  exact eq_comm

theorem splitWire (a b c d : Bool) :
    ∃ t u, T a b t = true ∧ T c d u = true := ⟨a ^^ b,c ^^ d,by simp [T]⟩

theorem equalityGadget : ∀ a b u v : Bool,
    (T a b u = true ∧ T a u v = true ∧ T b u v = true) ↔
    a = b ∧ u = false ∧ v = a := by decide

theorem zeroGadget : ∀ a x y z : Bool,
    (T a x y = true ∧ T a y z = true ∧ T a z x = true ∧ T x y z = true) ↔
    a = false ∧ x = false ∧ y = false ∧ z = false := by decide

theorem signedCycle : ∀ x y z : Bool,
    (∃ a b c : Bool, (a ^^ b) = x ∧ (b ^^ c) = y ∧ (c ^^ a) = z) ↔
    (x ^^ y ^^ z) = false := by decide

def dot (w x : Nat × Nat × Nat) := w.1*x.1 + w.2.1*x.2.1 + w.2.2*x.2.2
def mul (w x : Nat × Nat × Nat) := (w.1*x.1,w.2.1*x.2.1,w.2.2*x.2.2)
theorem productLoss :
    let u := (1,1,0)
    let v := (1,0,1)
    let x := (1,0,0)
    let y := (0,1,1)
    dot u x = dot u y ∧ dot v x = dot v y ∧ mul u v = x ∧
    dot (mul u v) x = 1 ∧ dot (mul u v) y = 0 := by decide

theorem doubleBasis (x y : Nat × Nat × Nat) :
    (dot (2,0,0) x = dot (2,0,0) y ∧ dot (0,2,0) x = dot (0,2,0) y ∧
     dot (0,0,2) x = dot (0,0,2) y) ↔ x = y := by
  simp [dot,Prod.ext_iff] <;> omega

theorem orStar (a b c d : Nat) (s : a+b=c+d) (t : a+2*b=c+2*d) :
    a = c ∧ b = d := by omega

theorem noEquivariant : ∀ a b c d : Bool,
    (a ^^ b ^^ c ^^ d) = true → ¬ (a=b ∧ b=c ∧ c=d ∧ d=a) := by decide

theorem tagFlip : ∀ s : Bool, (∀ x y : Bool, ((x ^^ y) ^^ s) =
    ((x ^^ s) ^^ (y ^^ s))) ↔ s = false := by decide

#print axioms wire
#print axioms splitWire
#print axioms equalityGadget
#print axioms zeroGadget
#print axioms signedCycle
#print axioms productLoss
#print axioms doubleBasis
#print axioms orStar
#print axioms noEquivariant
#print axioms tagFlip
end OneAleph
