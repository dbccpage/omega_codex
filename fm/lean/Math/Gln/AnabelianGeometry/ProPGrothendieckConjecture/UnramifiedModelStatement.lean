import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

namespace ProPGrothendieck
def UnramifiedOnModelStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω']
    [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') C' (A : Finset Ω)
    (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), p ≠ 2 → IsSubPadic p K → L = IntermediateField.adjoin K A → Cv L' C' → Continuous j →
    Function.Surjective j → j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype → (∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) → Continuous φ →
    IsOpen (φ.range : Set E) → (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω,
      (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s
end ProPGrothendieck
