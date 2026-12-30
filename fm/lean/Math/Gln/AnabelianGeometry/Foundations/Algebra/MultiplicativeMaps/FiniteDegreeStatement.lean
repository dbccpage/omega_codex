import Mathlib

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def iteratedFwdDiff {A k : Type} [AddCommGroup A] [AddCommGroup k] {m : ℕ} (h : Fin m → A) (f : A → k) :
    A → k :=
  (List.ofFn h).foldr (fun s g => fwdDiff s g) f

def MultiplicativeFiniteDegreeProd : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (A k : Type) [CommRing A] [Algebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] [Field k] [IsAlgClosed k] [CharP k p] (La : A → k) (B : ℕ),
    (∀ x y, La (x * y) = La x * La y) → La ≠ 0 →
    (∀ h : Fin (B + 1) → A, iteratedFwdDiff h La = 0) →
    ∃ m ≤ B, ∃ th : Fin m → (A →+* k), ∀ x, La x = ∏ i, th i x

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
