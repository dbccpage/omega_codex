import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedModelStatement

namespace ProPGrothendieck
def NuS {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (P : Set ℕ) : Subgroup (Ge L) :=
  sInf {U | U.Normal ∧ IsOpen (U : Set (Ge L)) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧
    ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U}
def OpenMapsToHyperbolicCurveGroup (R : ℕ → Set ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), p ≠ 2 → R p P → IsSubPadic p K → L = IntermediateField.adjoin K A →
    L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j → j.ker = (NuS L' C' P).map (Ge L').subtype →
    (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → Continuous φ → IsOpen (φ.range : Set E) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s
def HS : Prop := OpenMapsToHyperbolicCurveGroup fun p P => p ∈ P
end ProPGrothendieck
