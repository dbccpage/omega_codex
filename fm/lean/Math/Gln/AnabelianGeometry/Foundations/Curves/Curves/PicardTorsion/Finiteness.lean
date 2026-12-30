import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.FiniteFieldClosure
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace K

open B

theorem ClTorC_fin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite := by
  intro k F _ _ _ _ hs h N hN _
  rcases hs with h0 | hf
  · haveI := h0
    exact ClTorA_fin0 h N hN
  · exact ClTorB_fin k F hf h N hN

def PicZeroDivisibleFiniteFieldClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x

def PicZeroTorsionCardFiniteFieldClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) ∧ Nat.card (Pic0Tors k F N) = N ^ (2 * g)

theorem picDivisible_of_divisible_finiteFieldClosure (hFb : PicZeroDivisibleFiniteFieldClosure) : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite := by
  intro k F _ _ _ _ hs h N hN hN0
  rcases hs with h0 | hf
  · haveI := h0
    exact picZero_divisible_of_charZero h N hN
  · exact hFb k F hf h N hN hN0

end K
end PadicSections
