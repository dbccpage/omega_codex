import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

open Filter Classical

namespace PadicSections
namespace G

open B

def UltrafilterFamiliesMonomial : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] (t : ℕ) (h : Fin t → F), (∀ i, h i ≠ 0) →
  ∀ (ι : Type) (V : Ultrafilter ι) (Q : ι → ℕ) (r : ℕ) (e e' : ι → Fin r → Fin t → ℤ)
    (ga ga' : ι → Fin r → k) (Y : ι → Finset (HPlace k F)) (ps : ι → Fin r → HPlace k F → k) (de : ℝ),
    Tendsto Q (V : Filter ι) atTop → 0 < de →
    (∀ q, 2 ≤ Q q ∧ de * Q q ≤ (Y q).card) →
    (∀ q x, ga q x ≠ 0 ∧ ga' q x ≠ 0) →
    (∀ q, ∀ y ∈ Y q, (∀ i, y.1.valuation (h i) = 1 ∧ y.1.valuation (h i ^ (Q q - 1) - 1) < 1) ∧
      ∀ x, y.1.valuation (algebraMap k F (ga q x) * ∏ i, h i ^ e q x i -
          algebraMap k F (ps q x y)) < 1 ∧
        y.1.valuation (algebraMap k F (ga' q x) * ∏ i, h i ^ e' q x i -
          algebraMap k F (1 - ps q x y)) < 1) →
    (∀ η : ℝ, 0 < η → ∀ᶠ q in (V : Filter ι), ∀ x c,
      (((Y q).filter fun y => ps q x y = c).card : ℝ) ≤ η * Q q) →
    ∀ ep : ℝ, 0 < ep → Set.Infinite {kk : ℕ | ∀ η : ℝ, 0 < η → ∀ᶠ q in (V : Filter ι), ∀ x,
      ∃ Ps : F,
        (∃ (a : ℕ) (c : k) (n : Fin t → ℤ), 1 ≤ a ∧ c ≠ 0 ∧ (∀ i, (|n i| : ℝ) ≤ ep * Q q) ∧
          Ps ^ a = algebraMap k F c * ∏ i, h i ^ n i) ∧
        (∃ (b : ℕ) (c : k) (n : Fin t → ℤ), 1 ≤ b ∧ c ≠ 0 ∧ (∀ i, (|n i| : ℝ) ≤ ep * Q q) ∧
          (1 - Ps) ^ b = algebraMap k F c * ∏ i, h i ^ n i) ∧
        (∀ v : HPlace k F, (∀ i, v.1.valuation (h i) = 1) →
          v.1.valuation Ps = 1 ∧ v.1.valuation (1 - Ps) = 1) ∧
        ((((Y q).filter fun y =>
            ¬ y.1.valuation (Ps - algebraMap k F (ps q x y ^ p ^ kk)) < 1).card : ℝ) ≤ η * Q q) ∧
        ∀ K' : Subfield F, Set.range (algebraMap k F) ⊆ K' → (∀ i, h i ∈ K') → Ps ∈ K'}

end G
end PadicSections
