import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def pic0Set (k L : Type) [Field k] [Field L] [Algebra k L] : Set (Pic k L) :=
  Set.range (fun D : DegreeZeroDivisors k L => (QuotientAddGroup.mk (D : HDiv k L) : Pic k L))

def WeilFixedPlaceCount (Q : ℕ) (s : ConstantPreservingAut₃ k L) (P : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    {V : HPlace k L | (HPlace.push s)^[j] V = V}.Finite ∧
    (({V : HPlace k L | (HPlace.push s)^[j] V = V}.ncard : ℂ) =
      (Q : ℂ) ^ j + 1 - ((P.map (Int.castRingHom ℂ)).roots.map (· ^ j)).sum) ∧
    {x : Pic k L | x ∈ pic0Set k L ∧ (Pic.push s)^[j] x = x}.Finite ∧
    (({x : Pic k L | x ∈ pic0Set k L ∧ (Pic.push s)^[j] x = x}.ncard : ℂ) =
      ((P.map (Int.castRingHom ℂ)).roots.map (fun α => 1 - α ^ j)).prod)

def TateModuleCharpoly (p g : ℕ) (s : ConstantPreservingAut₃ k L) (P : Polynomial ℤ) : Prop :=
  ∀ (l c : ℕ), l.Prime → l ≠ p → 1 ≤ c → ∀ (x : Fin (2 * g) → Pic k L) (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
    (∀ i, x i ∈ pic0Set k L ∧ (l ^ c : ℕ) • x i = 0) →
    (∀ a : Fin (2 * g) → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i) →
    (∀ y ∈ pic0Set k L, (l ^ c : ℕ) • y = 0 → ∃ a : Fin (2 * g) → ℤ, y = ∑ i, a i • x i) →
    (∀ j, Pic.push s (x j) = ∑ i, M i j • x i) →
    (M.map (Int.cast : ℤ → ZMod (l ^ c))).charpoly = P.map (Int.castRingHom (ZMod (l ^ c)))

def WeilSchmidtFrobenius : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Algebra k L],
    (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) → IsFunField k L →
    ∀ (g : ℕ), IsGenus k L g → ∀ (d : ℕ), 1 ≤ d → ∀ s : ConstantPreservingAut₃ k L,
    (∀ c : k, s.σ (algebraMap k L c) = algebraMap k L (c ^ (p ^ d))) →
    (∀ x : L, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * g ∧
      (∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = ((p ^ d : ℕ) : ℝ)) ∧
      WeilFixedPlaceCount (p ^ d) s P ∧ TateModuleCharpoly p g s P

end HR
end G
end PadicSections
