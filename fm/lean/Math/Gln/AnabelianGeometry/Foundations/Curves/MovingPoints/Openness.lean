import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Admissibility

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem movingPointsDivisor_const_eq_smul {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
    {N : ℕ} (zP : Fin N → HPlace k K₁ → HPlace k F) (m : ℕ) (P : HPlace k K₁) :
    MovingPointsDivisor zP (fun _ => m) P = (m : ℤ) • MovingPointsDivisor zP (fun _ => 1) P := by
  unfold MovingPointsDivisor
  rw [Finset.smul_sum]
  simp

theorem divisor_linear_combination_identity {k F : Type} [Field k] [Field F] [Algebra k F] (D₀ J X B : HDiv k F)
    (n e m q : ℕ) (hq : (q : ℤ) = (n : ℤ) * e + m) :
    (q : ℤ) • (D₀ + J) + (e : ℤ) • (X + (B - (n : ℤ) • D₀) - (n : ℤ) • J) - ((e + 1 : ℕ) : ℤ) • B =
      ((m : ℤ) • D₀ - B) + (e : ℤ) • X - ((e + 1 : ℕ) : ℤ) • (0 : HDiv k F) + (m : ℤ) • J := by
  rw [hq]
  push_cast
  module

def MovingPolynomialCondition : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → MovingExactFormLocus k F p K₁

def CofiniteShiftIsParameter : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ t : F, dd (k := k) t ≠ 0 →
    {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite

def CramerMovingSection : Prop := ∀ (n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [Field F]
  [Algebra k F], IsFunField k F → ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
  ∀ (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) →
  ∀ (E : HDiv k F) (t : F) (P₀ : HPlace k K₁), dd (k := k) t ≠ 0 → IsAdmissibleMovingPlace zP E t P₀ →
    (∃ g : ℤ, IsGenus k F g ∧ 2 * g - 1 ≤ (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀).deg) →
  ∀ (a₀ : F) (X₀ : HDiv k F), a₀ ≠ 0 → IsDivOf k F a₀ X₀ →
    0 ≤ X₀ + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀ →
  ∃ (r : ℕ) (a : Fin r → F) (si : Fin r → K₁), (∀ q, si q ∈ P₀.1) ∧
    LinearSystemMember a (fun q => PlaceValue P₀ (si q)) = a₀ ∧
    {P : HPlace k K₁ | ¬ ((∀ q, si q ∈ P.1) ∧ LinearSystemMember a (fun q => PlaceValue P (si q)) ≠ 0 ∧
      ∃ X : HDiv k F, IsDivOf k F (LinearSystemMember a (fun q => PlaceValue P (si q))) X ∧
        0 ≤ X + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P)}.Finite

end G
end PadicSections
end
