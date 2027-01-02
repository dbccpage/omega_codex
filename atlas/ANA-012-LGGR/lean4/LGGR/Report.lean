module


@[expose] public section

/-! Report fibers, total decoders and signed Boolean disagreement. -/

namespace LGGR

universe u v w z

/-- Two inputs are equivalent precisely when their reports agree. -/
def reportKernel {X : Type u} {R : Type v} (p : X → R) : Setoid X where
  r x y := p x = p y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev IsCollision {X : Type u} {R : Type v} {A : Type w}
    (p : X → R) (q : X → A) (x y : X) : Prop :=
  p x = p y ∧ q x ≠ q y

/-- The decoder is defined on every possible report, including unrealized reports. -/
def FactorsThrough {X : Type u} {R : Type v} {A : Type w}
    (p : X → R) (q : X → A) : Prop :=
  ∃ d : R → A, ∀ x, d (p x) = q x

theorem collision_blocks_decoder {X : Type u} {R : Type v} {A : Type w}
    (p : X → R) (q : X → A) (x y : X) (h : IsCollision p q x y) :
    ¬ FactorsThrough p q := by
  rintro ⟨d, hd⟩
  exact h.2 ((hd x).symm.trans ((congrArg d h.1).trans (hd y)))

def bit (b : Bool) : Int := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl

def verdictDefect (localOk globalOk : Bool) : Int := bit globalOk - bit localOk

def tripleDefect (a b g : Bool) : Int := verdictDefect (a && b) g

@[simp] theorem tripleDefect_eq_product (a b g : Bool) :
    tripleDefect a b g = bit g - bit a * bit b := by
  cases a <;> cases b <;> cases g <;> decide

/-- A commuting backward map and a left inverse pull a repair witness back. -/
theorem pullback_repair {S : Type u} {X : Type v} {T : Type w} {Y : Type z}
    (ds : S → X) (dt : T → Y) (f : X → Y) (g₀ : T → S) (g₁ : Y → X)
    (comm : ∀ y, g₁ (dt y) = ds (g₀ y)) (left : ∀ h, g₁ (f h) = h) (h : X) :
    (∃ y, dt y = f h) → ∃ x, ds x = h := by
  rintro ⟨y, hy⟩
  exact ⟨g₀ y, (comm y).symm.trans ((congrArg g₁ hy).trans (left h))⟩

end LGGR
