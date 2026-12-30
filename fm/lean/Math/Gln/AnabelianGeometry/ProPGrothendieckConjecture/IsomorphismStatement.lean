import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

namespace ProPGrothendieck
def ProPIsomorphismUniquelyGeometric : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C : Set (ValuationSubring L)) (C' : Set (ValuationSubring L')) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (i : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), p ≠ 2 → p ∈ P → IsSubPadic p K →
    L.FG → Algebra.trdeg K L = 1 → C.Finite → Continuous i → Function.Surjective i → i.ker = (NuS L C P).map (Ge L).subtype →
    (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) →
    L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j → j.ker = (NuS L' C' P).map (Ge L').subtype →
    (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) →
    (∀ s t, i s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    ∃! f : L' ≃ₐ[K] L, ∃ θ : Ω' ≃ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = i s
end ProPGrothendieck
