import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InfiniteOuterImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def M1' (q : ℕ) : Prop := ¬ ∀ (p : ℕ) [Fact p.Prime] (k K Ω E : Type) [Field k] [Field K] [CharZero K] [Algebra k K] [IsGalois k K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L L' : IntermediateField K Ω) C C' [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E), p = q → IsSubPadic p k → Cv L C → Cv L' C' → Continuous j → Function.Surjective j →
    j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype → (∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) → Continuous φ →
    (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) → (∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) →
    ((Ge L').map j ⊔ Subgroup.centralizer ((Ge L').map j)).index = 0 → (∀ V, IsPlaceTrivialOnConstants K V → ∃ x ∈ Ge L, ∀ t : Ω ≃ₐ[L'] Ω, (∀ y ∈ V, V.valuation (t y - y) < 1) → j t ≠ φ x) →
      False
def M2' (q : ℕ) : Prop := ¬ ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (j : (Ω ≃ₐ[L] Ω) →* E), p = q → IsGaloisOverSubPadic p K → Cv L C → Continuous j → Function.Surjective j → j.ker = (MaxProPUnramifiedKernel L C p).map (Ge L).subtype → (∃ x ∈ Ge L, ∃ y ∈ Ge L, j (x * y) ≠ j (y * x)) → HasInfiniteOuterImage₂ {p} L C →
    (∀ V, IsPlaceTrivialOnConstants K V → ∀ t : Ω ≃ₐ[L] Ω, (∀ y ∈ V, V.valuation (t y - y) < 1) → j t = 1)
def M3' (q : ℕ) : Prop := ¬ ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField (PadicAlgCl p) Ω) (h : Ge M →* Q) (N : Subgroup (MulAut Q)) (x : Q) (S : Finset Ω) (U : OpenSubgroup Q),
    p = q → IsProPCurveGroup p ∅ h → (∃ x y : Q, x * y ≠ y * x) → (∀ n ∈ N, Continuous n) → MulAut.conj.range ≤ N → MulAut.conj.range.relIndex N = 0 →
    (∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N) →
    (∀ n ∈ N, (∀ u, u⁻¹ * n u ∈ U) → ∃ q, q * n x * q⁻¹ ∈ (Subgroup.zpowers x).topologicalClosure) → False
def M4' (q : ℕ) : Prop := ¬ ForAllBirationalOpenMaps fun p _ K _ _ _ _ L N _ => p = q → Algebra.trdeg K L = 1 → N = NuS L ∅ {p} → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ N) → ¬ HasInfiniteOuterImage₂ {p} L ∅
def M5' (q : ℕ) : Prop := ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C (t : Ω) D,
  p = q → P = {p} ∨ P = Set.univ → IsGaloisOverSubPadic p K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → IsThreePointSet (K := K) t D → HasInfiniteOuterImage₂ P _ D → P = Set.univ → C ≠ ∅
def M6' (q : ℕ) : Prop := ¬ ∀ (p : ℕ) [Fact p.Prime] (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (t : Ω) (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (h : Ge L →* Q) (z : MulAut Q), p = q → IsGaloisOverSubPadic p K → MissesAlgebraicNumber K → Transcendental K t → L = IntermediateField.adjoin K {t} →
    (∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap L Ω) ∉ C ↔ V.valuation (t * (1 - t)) = 1)) → Continuous h → Function.Surjective h → h.ker = NuS L C Set.univ → Continuous z →
    (∀ (s : Ω ≃ₐ[L] Ω) (κ : MulAut Q), (∀ u v : Ge L, v.1 = s * u.1 * s⁻¹ → h v = κ (h u)) → z * κ * z⁻¹ * κ⁻¹ ∈ MulAut.conj.range) → z ∈ MulAut.conj.range
def M7' (q : ℕ) : Prop := ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L' : IntermediateField K Ω) [Algebra.IsAlgebraic L' Ω] C'
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : (Ω ≃ₐ[L'] Ω) →* E), p = q → p ∈ P → IsGaloisOverSubPadic p K → L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j →
    j.ker = (NuS L' C' P).map (Ge L').subtype → (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → ¬ HasInfiniteOuterImage₂ P L' C' →
    False
def ProPExamplesConjunction : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → M1' q ∧ M2' q ∧ M3' q ∧ M4' q ∧ M5' q ∧ M6' q ∧ M7' q
end ProPGrothendieck.HyperbolicCurves
