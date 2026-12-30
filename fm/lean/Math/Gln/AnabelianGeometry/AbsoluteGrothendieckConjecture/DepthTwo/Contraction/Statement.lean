import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.K

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def groupRingBasisSubOne (O : Type) [CommRing O] {h k : ℕ} (m : Fin h) :
    AddMonoidAlgebra O (Fin h → ZMod (p ^ k)) :=
  AddMonoidAlgebra.single (Pi.single m 1) 1 - 1

def groupRingAugmentation {O : Type} [CommRing O] {h k : ℕ} (y : AddMonoidAlgebra O (Fin h → ZMod (p ^ k))) :
    O :=
  y.coeff.sum fun _ c => c

def augmentationBoundGroupRing : Prop :=
  ∀ (O : Type) [CommRing O] (h k j : ℕ)
    (y : Finset (Fin h) → AddMonoidAlgebra O (Fin h → ZMod (p ^ k)))
    (s : Fin h → Oˣ) (q : Fin h → Fin h → ZMod (p ^ k)) (π : Equiv.Perm (Fin h))
    (ε : Finset (Fin h) → Fin h → Oˣ),
    (∀ J' : Finset (Fin h), J'.card + 1 = j →
      ∑ i ∈ Finset.univ \ J', (AddMonoidAlgebra.single (q i) ((ε J' i : O) * (s i : O)) *
        groupRingBasisSubOne p O (π i)) * y (insert i J') = 0) →
    ∀ J : Finset (Fin h), J.card = j → ∃ c : O, groupRingAugmentation p (y J) = (p : O) ^ (j * k) * c

def groupRingEvalAtRoots {h k : ℕ} (y : (Fin h → ZMod (p ^ k)) → ℂ_[p]) (ζ : Fin h → ℂ_[p]) : ℂ_[p] :=
  ∑ a, y a * ∏ m, ζ m ^ (a m).val

def contractionCoeffAtRoots {h k : ℕ} (s : Fin h → ℂ_[p]) (q : Fin h → Fin h → ZMod (p ^ k))
    (π : Equiv.Perm (Fin h)) (i : Fin h) (ζ : Fin h → ℂ_[p]) : ℂ_[p] :=
  s i * (∏ m, ζ m ^ (q i m).val) * (ζ (π i) - 1)

def augmentationBoundAtTorsionPoints : Prop :=
  ∀ (h k j : ℕ) (y : Finset (Fin h) → (Fin h → ZMod (p ^ k)) → ℂ_[p]) (B : ℝ)
    (s : Fin h → ℂ_[p]) (q : Fin h → Fin h → ZMod (p ^ k)) (π : Equiv.Perm (Fin h))
    (ε : Finset (Fin h) → Fin h → ℂ_[p]),
    (∀ i, s i ≠ 0) → (∀ J' i, i ∉ J' → ε J' i ≠ 0) → (∀ J a, ‖y J a‖ ≤ B) →
    (∀ J' : Finset (Fin h), J'.card + 1 = j → ∀ ζ : Fin h → ℂ_[p], (∀ m, ζ m ^ (p ^ k) = 1) →
      ∑ i ∈ Finset.univ \ J', ε J' i * contractionCoeffAtRoots p s q π i ζ * groupRingEvalAtRoots p (y (insert i J')) ζ = 0) →
    ∀ J : Finset (Fin h), J.card = j → ‖∑ a, y J a‖ ≤ B * ((p : ℝ)⁻¹) ^ (j * k)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.K
