import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} (p : ℕ)
def ClosedCommutatorInCompleteCurve (N : Subgroup (Ge L)) : Subgroup (Ge L) := (⁅N, N⁆ ⊔ MaxProPUnramifiedKernel L ∅ p).topologicalClosure
end
def AW (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [Field Ω] [Algebra K Ω] (L L' : IntermediateField K Ω) [Group E],
    Subgroup (Ge L') → ((Ω ≃ₐ[L] Ω) →* E) → ((Ω ≃ₐ[L'] Ω) →* E) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L L' : IntermediateField K Ω) C
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (N : Subgroup (Ge L')) (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E),
    p ≠ 2 → Cv L C → Cv L' ∅ → (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L' ∅ p) → Continuous j → Function.Surjective j →
    j.ker = (ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N)).map (Ge L').subtype → Continuous φ → Function.Surjective φ → (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) →
    (∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) → T p K Ω E L L' N φ j
def M2 : Prop := AW fun p _ K _ _ _ _ _ L L' _ N _ _ => N = ⊤ → ∀ [Algebra ℚ_[p] K], FiniteDimensional ℚ_[p] K → Nonempty (L' →ₐ[K] L)
def M1 : Prop := AW fun p _ K Ω _ _ _ _ L L' _ N _ _ => N = ⊤ → IsSubPadic p K →
  ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ ∀ z ∈ L', θ z ∈ L ⊔ algebraicClosure K Ω
def M3 : Prop := AW fun p _ K Ω _ _ _ _ L L' _ N φ j => IsSubPadic p K → IsClosed (N : Set (Ge L')) → (N.map (Ge L').subtype).Normal →
  MaxProPUnramifiedKernel L' ∅ p ≤ N → N ≤ ClosedCommutatorInCompleteCurve p ⊤ → ∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧
    ∀ s ∈ Ge L, ∀ t, (∀ x, θ (t x) = s (θ x)) → ∃ n ∈ N, j t = φ s * j n.1
end ProPGrothendieck
