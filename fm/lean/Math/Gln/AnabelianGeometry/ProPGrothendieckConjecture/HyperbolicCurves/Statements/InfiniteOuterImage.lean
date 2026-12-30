import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def InfiniteImageNonInertialCase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k K Ω E : Type) [Field k] [Field K] [CharZero K] [Algebra k K] [IsGalois k K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L L' : IntermediateField K Ω) C C' [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E), p ≠ 2 → IsSubPadic p k → Cv L C → Cv L' C' → Continuous j → Function.Surjective j →
    j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype → (∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) → Continuous φ →
    (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) → (∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) →
    ((Ge L').map j ⊔ Subgroup.centralizer ((Ge L').map j)).index = 0 → (∀ V, IsPlaceTrivialOnConstants K V → ∃ x ∈ Ge L, ∀ t : Ω ≃ₐ[L'] Ω, (∀ y ∈ V, V.valuation (t y - y) < 1) → j t ≠ φ x) →
      (∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s)
def InertiaElementCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (j : (Ω ≃ₐ[L] Ω) →* E), p ≠ 2 → IsGaloisOverSubPadic p K → Cv L C → Continuous j → Function.Surjective j → j.ker = (MaxProPUnramifiedKernel L C p).map (Ge L).subtype → (∃ x ∈ Ge L, ∃ y ∈ Ge L, j (x * y) ≠ j (y * x)) → HasInfiniteOuterImage₂ {p} L C →
    ∀ x ∈ (Ge L).map j, (∃ V, IsPlaceTrivialOnConstants K V ∧ ∃ t : Ω ≃ₐ[L] Ω, (∀ y ∈ V, V.valuation (t y - y) < 1) ∧ j t = x) ↔
      ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ q ∈ (Ge L).map j, q * e * x * (q * e)⁻¹ ∈ (Subgroup.zpowers x).topologicalClosure
end ProPGrothendieck.HyperbolicCurves
