import Mathlib

namespace PadicSections
namespace G

def cntCob {De : Type} [Mul De] [TopologicalSpace De] {n : ℕ} (c : De → De → ZMod n) : Prop :=
  ∃ β : De → ZMod n, IsLocallyConstant β ∧ ∀ g g', c g g' = β g + β g' - β (g * g')

def cntPullCob {Ga De : Type} [Mul Ga] [Mul De] {n : ℕ} (pi : Ga → De) (c : De → De → ZMod n)
    (b : Ga → ZMod n) : Prop :=
  ∀ x y, c (pi x) (pi y) = b x + b y - b (x * y)

def inertiaCochainStep : Prop :=
  ∀ (n : ℕ) (Ga De Z : Type) [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [CompactSpace Ga] [Group De] [TopologicalSpace De] [IsTopologicalGroup De] [T2Space De]
    [Infinite Z] (pi : Ga →* De), Continuous pi → Function.Surjective pi →
    ∀ cz : Z → Ga, (∀ z, pi (cz z) = 1) →
    (∀ χ : Ga →* Multiplicative (ZMod n), Continuous χ →
      {z | χ (cz z) ≠ 1}.Finite ∧ ∑ᶠ z, Multiplicative.toAdd (χ (cz z)) = 0) →
    (∀ f : Z → ZMod n, (Function.support f).Finite → ∑ᶠ z, f z = 0 →
      ∃ χ : Ga →* Multiplicative (ZMod n), Continuous χ ∧
        ∀ z, Multiplicative.toAdd (χ (cz z)) = f z) →
    (∀ b : Ga → ZMod n, IsLocallyConstant b →
      (∀ x y, pi y = 1 → b (x * y) = b x + b y ∧ b (y * x) = b y + b x) →
      (∀ z, b (cz z) = 0) → ∀ y, pi y = 1 → b y = 0) →
    ∀ (c1 cph : De → De → ZMod n) (b1 bph : Ga → ZMod n) (z0 : Z) (F : Finset Z),
      IsLocallyConstant b1 → IsLocallyConstant bph →
      cntPullCob pi c1 b1 → cntPullCob pi cph bph → c1 1 1 = 0 → cph 1 1 = 0 →
      (∀ z, b1 (cz z) = Set.indicator {z0} (fun _ => (1 : ZMod n)) z) →
      (∀ z, bph (cz z) = Set.indicator (F : Set Z) (fun _ => (1 : ZMod n)) z) →
      ∀ r : ℕ, cntCob (fun g g' => cph g g' - (r : ZMod n) * c1 g g') ↔ (r : ZMod n) = F.card

end G
end PadicSections
