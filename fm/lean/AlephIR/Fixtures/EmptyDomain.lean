-- Adversarial: empty domain (spec section 1, Factors vs FiberConstant).
-- Identical declaration types; at X = Empty, R = Unit, D = Empty fiber
-- constancy is vacuous while a total decoder would inhabit Empty.
-- Same type tree must not promote; the separating instance is the evidence.
namespace Adv.EmptyDomain

def FiberConstant {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  ∀ x₁ x₂, r x₁ = r x₂ → d x₁ = d x₂

def Factors {X Y Z : Type} (r : X → Y) (d : X → Z) : Prop :=
  ∃ g : Y → Z, ∀ x, g (r x) = d x

theorem separated :
    FiberConstant (Empty.elim : Empty → Unit) (id : Empty → Empty) ∧
    ¬ Factors (Empty.elim : Empty → Unit) (id : Empty → Empty) :=
  ⟨(fun x => nomatch x), fun ⟨g, _⟩ => Empty.elim (g ())⟩

theorem defs_not_equal :
    ¬ ∀ {X Y Z : Type} (r : X → Y) (d : X → Z), FiberConstant r d = Factors r d := by
  intro h
  have hEq := h (Empty.elim : Empty → Unit) (id : Empty → Empty)
  have s1 := separated.1
  rw [hEq] at s1
  exact separated.2 s1

end Adv.EmptyDomain
