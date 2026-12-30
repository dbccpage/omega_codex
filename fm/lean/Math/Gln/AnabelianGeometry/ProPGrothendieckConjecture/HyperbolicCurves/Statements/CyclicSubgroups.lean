import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def NoStableCyclicSubgroupClass : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField (PadicAlgCl p) Ω) (h : Ge M →* Q) (N : Subgroup (MulAut Q)) (x : Q) (S : Finset Ω) (U : OpenSubgroup Q),
    p ≠ 2 → IsProPCurveGroup p ∅ h → (∃ x y : Q, x * y ≠ y * x) → (∀ n ∈ N, Continuous n) → MulAut.conj.range ≤ N → MulAut.conj.range.relIndex N = 0 →
    (∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N) →
    (∀ n ∈ N, (∀ u, u⁻¹ * n u ∈ U) → ∃ q, q * n x * q⁻¹ ∈ (Subgroup.zpowers x).topologicalClosure) → x = 1
def MaximalProPKernel {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (P : Set ℕ) : Subgroup (Ge L) :=
  sInf {U | U.Normal ∧ IsOpen (U : Set (Ge L)) ∧ ∀ q, q.Prime → q ∣ U.index → q ∈ P}
def ForAllBirationalOpenMaps (T : ∀ (_ : ℕ) (_ : Set ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω), Subgroup (Ge L) → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω'] (N : Subgroup (Ge L'))
    (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E),
    p ≠ 2 → p ∈ P → IsGaloisOverSubPadic p K → L.FG → L'.FG → Continuous j → Function.Surjective j → j.ker = N.map (Ge L').subtype → Continuous φ → IsOpen (φ.range : Set E) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    T p P K Ω' L' N (∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s)
def BirationalMapToCompleteCurve : Prop := ForAllBirationalOpenMaps fun p _ K _ _ _ _ L N g => Algebra.trdeg K L = 1 → N = NuS L ∅ {p} → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ N) → HasInfiniteOuterImage₂ {p} L ∅ → g
def HasTripodInfiniteImage (P : Set ℕ) (K : Type) [Field K] : Prop := ∀ C, IsThreePointSet (K := K) (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) C → HasInfiniteOuterImage₂ P _ C
def N4 : Prop := ForAllBirationalOpenMaps fun p P K _ _ _ _ L N g => Algebra.trdeg K L ≠ 0 → N = MaximalProPKernel L P → HasTripodInfiniteImage {p} K ∨ P = Set.univ ∧ MissesAlgebraicNumber K → g
def SurfaceFunctionFieldExample : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllBirationalOpenMaps fun p P K _ _ _ _ L N _ => p = q → P = {p} → Algebra.trdeg K L = 2 → N = MaximalProPKernel L P → ¬ HasTripodInfiniteImage {p} K
end ProPGrothendieck.HyperbolicCurves
