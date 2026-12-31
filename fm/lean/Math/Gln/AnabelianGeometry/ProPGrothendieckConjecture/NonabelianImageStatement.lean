import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

namespace ProPGrothendieck
def NonabelianImageTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), p ≠ 2 → p ∈ P → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    L = IntermediateField.adjoin K A → L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j →
    j.ker = (NuS L' C' P).map (Ge L').subtype → Continuous φ → (∃ x y : Ge L', j x.1 ∈ φ.range ∧ j y.1 ∈ φ.range ∧ x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    IsOpen (φ.range : Set E) ∧ ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s
def NonabelianImageTheorem₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω)
    [Algebra.IsAlgebraic L Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] (g : ℕ) (a b : Fin g → Q) (j : Q →* E)
    (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) (φ : (Ω ≃ₐ[L] Ω) →* E), p ≠ 2 → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → π.ker = j.range → L.FG → Continuous φ →
    (∀ s c, (π (φ s) c : Ω) = s c) → (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∃ x y, j x ∈ φ.range ∧ j y ∈ φ.range ∧ x * y ≠ y * x) → IsOpen (φ.range : Set E)
end ProPGrothendieck
