import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def HasNonconstantProPUnit (p : ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) : Prop :=
  ∃ u : Ω, Transcendental K u ∧ (∀ s ∈ MaxProPUnramifiedKernel L C p, s.1 u = u) ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → V.valuation u = 1
def ForAllMapsOverSubPadicGalois (T : ℕ → (_ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (k K Ω E : Type) [Field k] [Field K] [CharZero K] [Algebra k K] [IsGalois k K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L L' : IntermediateField K Ω) C C' [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E), p ≠ 2 → IsSubPadic p k → Cv L C → Cv L' C' → Continuous j → Function.Surjective j →
    j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype → (∃ x ∈ Ge L, ∃ y ∈ Ge L, φ (x * y) ≠ φ (y * x)) → Continuous φ →
    (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) → (∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) →
    T p (HasNonconstantProPUnit p L' C') (((Ge L').map j ⊔ Subgroup.centralizer ((Ge L').map j)).index = 0)
      (∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s)
      (∀ n ≠ 0, ∃ z : K, IsPrimitiveRoot z n)
def UnitInfiniteImageGeometric : Prop := ForAllMapsOverSubPadicGalois fun _ u i g _ => u → i → g
def ForAllOuterCentralizers (T : ℕ → (_ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField (PadicAlgCl p) Ω) C (h : Ge M →* Q) (N : Subgroup (MulAut Q)) (z : MulAut Q) (S : Finset Ω),
    p ≠ 2 → IsProPCurveGroup p C h → (∃ x y : Q, x * y ≠ y * x) → (∀ n ∈ N, Continuous n) → MulAut.conj.range ≤ N → Continuous z → (∀ n ∈ N, z * n * z⁻¹ * n⁻¹ ∈ MulAut.conj.range) →
    (∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N) →
    T p (HasNonconstantProPUnit p M C) (MulAut.conj.range.relIndex N = 0)
      (∃ θ : Ω ≃ₐ[PadicAlgCl p] Ω, (∀ x, θ x ∈ M ↔ x ∈ M) ∧ ∀ u u' : Ge M, (∀ x, u.1 (θ x) = θ (u'.1 x)) → z (h u) = h u') (z ∈ MulAut.conj.range)
def CentralizerGeometricOfUnit : Prop := ForAllOuterCentralizers fun _ u i g _ => u → i → g
def NonconstantUnitExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllMapsOverSubPadicGalois fun p u i _ r => p = q → u → i → ¬ r) ∧ (¬ ForAllMapsOverSubPadicGalois fun p u _ g _ => p = q → u → g) ∧
  (¬ ForAllOuterCentralizers fun p u i _ n => p = q → u → i → n) ∧ ¬ ForAllOuterCentralizers fun p u _ g _ => p = q → u → g
end ProPGrothendieck.HyperbolicCurves
