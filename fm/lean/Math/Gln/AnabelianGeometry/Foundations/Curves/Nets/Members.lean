import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsNetMember (y g : F) (F0 : HDiv k F) (s : Fin 3 → k) (D : HDiv k F) : Prop :=
  IsDivOf k F (algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g) (D - F0)

def IsReducedEffectiveDivisor₂ (D : HDiv k F) : Prop := 0 ≤ D ∧ ∀ V, D V ≤ 1

def HasReducedMember (y g : F) (F0 : HDiv k F) (s : Fin 3 → k) : Prop :=
  s ≠ 0 ∧ ∃ D, IsNetMember y g F0 s D ∧ IsReducedEffectiveDivisor₂ D

def HasReducedResidualMember (y g : F) (F0 : HDiv k F) (x : HPlace k F) (s : Fin 3 → k) : Prop :=
  s ≠ 0 ∧ ∃ D, IsNetMember y g F0 s D ∧ 1 ≤ D x ∧ IsReducedEffectiveDivisor₂ (D - Finsupp.single x 1)

def HasNetExtension (y : F) (B0 : HDiv k F) : Prop :=
  ∃ (g : F) (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F),
    IsReducedEffectiveDivisor₂ W ∧ (∀ V, B0 V = 0 ∨ W V = 0) ∧ Function.Surjective φ ∧
    LinearIndependent k ![(1 : F), y, g] ∧ InL (B0 + W) y ∧ InL (B0 + W) g ∧
    (∀ s, N.Red s ↔ HasReducedMember y g (B0 + W) s) ∧
    (∀ x s, N.RedX x s ↔ HasReducedResidualMember y g (B0 + W) (φ x) s) ∧
    (∀ x s, s ≠ 0 → (N.l x s = 0 ↔ ∃ D, IsNetMember y g (B0 + W) s D ∧ 1 ≤ D (φ x))) ∧
    (∀ x s, (B0 + W) (φ x) = 0 → (N.l x s = 0 ↔
      (φ x).1.valuation (algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g) < 1)) ∧
    {c : k | ¬ N.Red ![-c, 1, 0]}.Finite

variable (k F) in
def NetExistsOddChar (p : ℕ) : Prop :=
  IsFunField k F → IsAlgClosed k → CharP k p → p.Prime → p ≠ 2 →
  ∀ (y : F) (Z B0 : HDiv k F), IsDivOf k F y (Z - B0) → 0 ≤ Z → (∀ V, Z V = 0 ∨ B0 V = 0) →
    IsReducedEffectiveDivisor₂ B0 → B0 ≠ 0 → HasNetExtension y B0

end G
end PadicSections
