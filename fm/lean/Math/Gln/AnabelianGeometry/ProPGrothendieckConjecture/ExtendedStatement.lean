import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

namespace ProPGrothendieck
def SubPadicHypothesesMetProperly : Prop := ∀ q g₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ g₀ → ¬ ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ g a b h => p = q → g = g₀ → IsSubPadic p K →
  (∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ActsOnSecondHomologyBy₂ L p a b h s (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ)) → h.ker ≤ MaxProPUnramifiedKernel L ∅ p
def ThreePuncturedLineNonabelianQuotient : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) C, Cv L C → ((MaxProPUnramifiedKernel L C p).map (Ge L).subtype).Normal ∧
    IsClosed ((MaxProPUnramifiedKernel L C p).map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) ∧
    (IsSubPadic p K → 3 ≤ {V ∈ C | V ≠ ⊤ ∧ ∀ c, algebraMap K L c ∈ V}.ncard → ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C p)
end ProPGrothendieck
