import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.GaloisStatements

namespace PadicSections
namespace G

open B V

def FundamentalIdentityRamification : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E],
    IsFunField k F → FiniteDimensional F E → Algebra.IsSeparable F E →
    IsFunField k E ∧ ∀ P : HPlace k F, ∃ (S : Finset (HPlace k E)) (e : HPlace k E → ℕ),
      (∀ W, W ∈ S ↔ PlaceLiesOver₅ W P) ∧ (∀ W ∈ S, 0 < e W ∧ LiesOverWithRamificationIndex W P (e W)) ∧
      ∑ W ∈ S, e W = Module.finrank F E

def WildInertiaLifting : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] [CharP Ω p] (w : ValuationSubring Ω),
    (∀ a ∈ w, ∃ c : K, w.valuation (a - algebraMap K Ω c) < 1) →
    ∀ (L : IntermediateField K Ω), FiniteDimensional K L → IsGalois K L →
    ∀ (τ : L ≃ₐ[K] L) (n : ℕ), τ ^ (p ^ n) = 1 → (∀ a : L, ((τ a : L) : Ω) ∈ w ↔ (a : Ω) ∈ w) →
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a, σ a ∈ w ↔ a ∈ w) ∧ (∀ a ∈ w, w.valuation (σ a - a) < 1) ∧
      (∀ a : Ω, a ≠ 0 → w.valuation (σ a * a⁻¹ - 1) < 1) ∧ ∀ x : L, σ x = ((τ x : L) : Ω)

end G
end PadicSections
