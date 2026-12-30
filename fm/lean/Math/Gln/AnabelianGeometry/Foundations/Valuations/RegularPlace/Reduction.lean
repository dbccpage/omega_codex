import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.Statement

noncomputable section

namespace PadicSections
namespace G

def ExistsRegularPlaceAtConstant : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ x : HE.Cl K, x ∉ HE.kSet (K := K) p → ∀ F0 : Finset (HE.Cl K),
    ∃ E : Set (HE.Cl K), E.Finite ∧ ∀ c ∈ HE.kSet (K := K) p, c ∉ E →
    ∃ W : ValuationSubring (HE.Cl K), W.valuation (x - c) < 1 ∧ ∀ f ∈ F0, f ∈ W

def TameInertiaAtRegularPlace : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (x c : HE.Cl K) (F0 : Finset (HE.Cl K)) (W : ValuationSubring (HE.Cl K)),
    W.valuation (x - c) < 1 → (∀ f ∈ F0, f ∈ W) →
    ∃ v : HE.Cl K → ℚ, 0 < v (x - c) ∧ (∀ f ∈ F0, f ≠ 0 → 0 ≤ v f) ∧
      (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
      (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b)) ∧
      (∀ a ∈ HE.kSet (K := K) p, a ≠ 0 → v a = 0) ∧
      ∀ F1 : Finset (HE.Cl K), ∀ U : Set (HE.GK K), IsOpen U → (1 : HE.GK K) ∈ U →
      ∃ g ∈ U, (∀ a ∈ HE.kSet (K := K) p, g a = a) ∧ ∃ (M : ℕ) (nf : HE.Cl K → ℤ), 0 < M ∧
        (∀ f ∈ F1, f ≠ 0 → (nf f : ℚ) = M * v f) ∧
        ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : HE.Cl K, IsPrimitiveRoot ze N ∧
          ∀ f ∈ F1, f ≠ 0 → ∀ w : HE.Cl K, w ^ N = f → g w = ze ^ nf f * w

theorem existsTameInertiaElement_of (ha : ExistsRegularPlaceAtConstant) (hb : TameInertiaAtRegularPlace) : ExistsTameInertiaElement := by
  intro p hp ka K _ _ _ _ _ hK x hx F0
  obtain ⟨E, hE, hEc⟩ := ha p hp ka K hK x hx F0
  refine ⟨E, hE, fun c hc hcE => ?_⟩
  obtain ⟨W, hW, hF⟩ := hEc c hc hcE
  exact hb p hp ka K hK x c F0 W hW hF

end G
end PadicSections
