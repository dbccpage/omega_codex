import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def valuationRingAdjoinSubring {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁) (t : L) :
    Subring L :=
  Subring.closure (Set.range (fun c : O => algebraMap k₁ L (c : k₁)) ∪ {t})

def IntegralOverPolynomialRing : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ b ∈ gaussIntegralClosure O z,
      ∃ (m : ℕ) (s : Fin m → L), (∀ j, s j ∈ valuationRingAdjoinSubring O z) ∧ b ^ m + ∑ j, s j * b ^ (j : ℕ) = 0

def IntegralOverInversePolynomialRing : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ b ∈ gaussIntegralClosureInv O z,
      ∃ (m : ℕ) (s : Fin m → L), (∀ j, s j ∈ valuationRingAdjoinSubring O z⁻¹) ∧ b ^ m + ∑ j, s j * b ^ (j : ℕ) = 0

def IntegralMulInvPowIntegral : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (z : L), z ≠ 0 →
    ∀ b ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ N : ℕ, b * z⁻¹ ^ N ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹

end G
end PadicSections
