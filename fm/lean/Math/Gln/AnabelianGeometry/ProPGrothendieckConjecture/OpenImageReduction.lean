import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenSubgroupStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open ProPGrothendieck.HigherDimensionalSources (HasVarietySource)
section
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q]
def IsProSigmaWithOddPrime : Prop := p ≠ 2 ∧ p ∈ P ∧ ∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P
def IsSurfaceOrFreeProSigma : Prop := (∃ (g : ℕ) (a b : Fin g → Q), SfS P a b) ∨ ∃ (r : ℕ) (a : Fin r → Q), FeS P a
def IsTopologicallyFinitelyGenerated₃ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (N : Subgroup E) : Prop :=
  ∃ s : Finset E, N = (Subgroup.closure (s : Set E)).topologicalClosure
variable {Q} {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (k ≃ₐ[K] k))
def IsProSigmaExtension : Prop := IsProSigmaWithOddPrime p P Q ∧ Continuous j ∧ Function.Injective j ∧ π.ker = j.range
def IsCurveGroupExtension (b : Prop) : Prop := ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (M : IntermediateField K Ω) (_ : Algebra.IsAlgebraic M Ω) (D : Set _)
  (i : (Ω ≃ₐ[M] Ω) →* E) (e : algebraicClosure K Ω ≃ₐ[K] k), M.FG ∧ Algebra.trdeg K M = 1 ∧ D.Finite ∧ (b → D = ∅) ∧ Continuous i ∧ Function.Surjective i ∧
    i.ker = (NuS M D P).map (Ge M).subtype ∧ ∀ (t : Ω ≃ₐ[M] Ω) (x y : algebraicClosure K Ω), (y : Ω) = t x → e y = π (i t) (e x)
def HasSourceWithFibreIn (Z : Subgroup E) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω) (A : Finset Ω)
    (e : algebraicClosure K Ω ≃ₐ[K] k) (φ : (Ω ≃ₐ[L] Ω) →* E), (L = adjoin K (A : Set Ω) ∧ Algebra.trdeg K L = n ∧ Continuous φ ∧ φ.range = ⊤ ∧
    (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
    ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) ∧
    ∃ x ∈ L, Transcendental K x ∧ ∀ s : Ω ≃ₐ[L] Ω, (∀ z, IsAlgebraic K⟮x⟯ z → s z = z) → φ s ∈ Z
end
def ForallProfiniteGroups₂ (T : ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], IsProSigmaWithOddPrime p P Q → T p P Q
def ForallProSigmaExtensions (T : ExtensionCondition₂) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K k Q E : Type) [Field K] [CharZero K] [Field k] [Algebra K k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Q →* E) (π : E →* (k ≃ₐ[K] k)),
  IsProSigmaExtension p P j π → T p P K k Q E j π
def SchreierForClosedSurfaces : Prop := ForallProSigmaExtensions fun p _ P _ _ Q E _ _ _ _ _ _ _ j _ => ∀ (g : ℕ) (a b : Fin g → Q) (R : Subgroup E), SfS P a b → IsOpen (R : Set E) →
  ∃ (n : ℕ) (a' b' : Fin n → R.comap j), SfS P a' b' ∧ ∀ (s : R) u, ConjActsOnSecondHomologyBy p a b j s.1 u ↔ ConjActsOnSecondHomologyBy p a' b' (j.subgroupComap R) s u
def ProSigmaFreeSchreier : Prop := ForallProfiniteGroups₂ fun p _ P Q _ _ _ => ∀ V : Subgroup Q, IsOpen (V : Set Q) → IsProSigmaWithOddPrime p P V ∧
  ∀ (r : ℕ) (a : Fin r → Q), FeS P a → ∃ a' : Fin (rk V r) → V, FeS P a'
def SurfaceOrFreeGroupProperties : Prop := ForallProfiniteGroups₂ fun p _ P Q _ _ _ => IsSurfaceOrFreeProSigma P Q → IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ (∀ d : Q, IsOfFinOrder d → d = 1) ∧
  (∀ (V : OpenSubgroup Q) d, (∀ v ∈ V, d * v = v * d) → d = 1) ∧ ∃ x y : Q, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} {1}
def FinitelyGeneratedNormalTrivial : Prop := ForallProfiniteGroups₂ fun p _ P Q _ _ _ => IsSurfaceOrFreeProSigma P Q → ∀ N : Subgroup Q, N.Normal → IsTopologicallyFinitelyGenerated₃ N → N ≤ primeSetResidualKernel {p} {1} → N = ⊥
def LevelProPQuotientSubgroups : Prop := ForallProfiniteGroups₂ fun p _ _ Q _ _ _ => ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] (V : Subgroup Q) (q : V →* F), IsOpen (V : Set Q) → ProfiniteSurfaceGroupLocal.Up p V q →
  (∀ O, IsOpenNormalOfPPowerIndex p O V ↔ ∃ O0 : Subgroup F, IsOpen (O0 : Set F) ∧ O0.Normal ∧ O = (O0.comap q).map V.subtype) ∧
  ∀ O0 : Subgroup F, IsOpen (O0 : Set F) → O0.Normal → (∀ r, rk O0 (rk V r) = rk ((O0.comap q).map V.subtype) r) ∧ ∀ n (c : Q → Q) (μ : F → F) u,
    (∀ v : V, ∃ v' : V, (v' : Q) = c v ∧ q v' = μ (q v)) → (ActsOnExteriorPowerBy p ((O0.comap q).map V.subtype) n c u ↔ ActsOnExteriorPowerBy p O0 n μ u)
def CurveOnLevelOfDeeperLevel : Prop := ForallProfiniteGroups₂ fun p _ P Q _ _ _ => ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (r : ℕ) (T : BranchedGaloisCover k Q), ProSigmaFreeGroups.IsFreeProSigmaOfRank p P Q r → Nonempty (k →+* L0.Qb p) →
  (∀ W : OpenNormalSubgroup Q, ∃ V ≤ W, ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (q : V.toSubgroup →* F) T1 i, ProfiniteSurfaceGroupLocal.Up p V.toSubgroup q → Quo T V.toSubgroup q T1 i → ∃ K1, Sol T1 (rk V.toSubgroup r) K1) →
  ProSigmaFreeGroups.EveryFreeLevelHasCurve p r T
def Q0 : Prop := ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => ∃ (F G : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
  (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
  (_ : TotallyDisconnectedSpace G) (i : F →* G) (ρ : G →* (k ≃ₐ[K] k)) (m : E →* G), IsProSigmaExtension p {p} i ρ ∧ Continuous m ∧ Function.Surjective m ∧ ρ.comp m = π ∧
    m.ker = (primeSetResidualKernel {p} {1}).map j ∧ (∀ (g : ℕ) (a b : Fin g → Q), SfS P a b → ∃ a' b' : Fin g → F, SfS {p} a' b' ∧ ∀ s u, ConjActsOnSecondHomologyBy p a b j s u ↔ ConjActsOnSecondHomologyBy p a' b' i (m s) u) ∧
    ∀ (r : ℕ) (a : Fin r → Q), FeS P a → (∃ a' : Fin r → F, FeS {p} a') ∧ ∀ (I : _ → Prop) (χ : _ → ℤ_[p]),
      HasTopPowerWeightWithin p r (fun s c => I (π s) ∧ IsConjugationBy₂ j s c) (fun s => χ (π s)) ⊤ → HasTopPowerWeightCofinally p r (fun s c => I (ρ s) ∧ IsConjugationBy₂ i s c) fun s => χ (ρ s)
def ConditionPassesToOpenSubgroups : Prop := ForallProSigmaExtensions fun p _ _ _ _ _ E _ _ _ _ _ _ _ j _ => ∀ (r : ℕ) (I : E → Prop) (χ : E → ℤ_[p]) (W : Subgroup E), IsOpen (W : Set E) →
  HasTopPowerWeightCofinally p r (fun s c => I s ∧ IsConjugationBy₂ j s c) χ → HasTopPowerWeightCofinally p (rk (W.comap j) r) (fun (s : W) c => I s ∧ IsConjugationBy₂ (j.subgroupComap W) s c) (fun s => χ s) ∧
    ∃ R ≤ W, IsOpen (R : Set E) ∧ HasTopPowerWeightWithin p (rk (R.comap j) r) (fun (s : R) c => I s ∧ IsConjugationBy₂ (j.subgroupComap R) s c) (fun s => χ s) ⊤
def FiniteCoversOfSource : Prop := ForallProSigmaExtensions fun _ _ _ _ _ _ E _ _ _ _ _ _ _ _ π => ∀ (R R' : Subgroup E) n, R' ≤ R → IsOpen (R' : Set E) → HasVarietySource π R n → HasVarietySource (π.comp R'.subtype) ⊤ n
def CurveImageFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (h : Ge L →* E),
  IsSubPadic p K → Cv L C → Continuous h → klJ L C ⊆ h.ker → IsTopologicallyFinitelyGenerated₃ h.range
def SourceDimensionReduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (K k E : Type) [Field K] [CharZero K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* (k ≃ₐ[K] k)) (Z : Subgroup E) n, IsSubPadic p K →
  (∀ N ≤ Z, N.Normal → IsTopologicallyFinitelyGenerated₃ N → N = ⊥) → HasSourceWithFibreIn π Z (n + 2) → HasSourceWithFibreIn π Z (n + 1)
def CurveSurjectionAsGeometricQuotient : Prop := ForallProSigmaExtensions fun _ _ P K k Q E _ _ _ _ _ _ _ j π => HasVarietySource π ⊤ 1 → ∃ (K1 Ω : Type) (_ : Field K1) (_ : Algebra K K1) (_ : FiniteDimensional K K1) (_ : Field Ω)
  (_ : Algebra K1 Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K1 Ω) (C : _) (e : algebraicClosure K1 Ω ≃+* k) (φ : (Ω ≃ₐ[L] Ω) →* E) (h : Ge L →* Q),
  Cv L C ∧ Continuous φ ∧ Function.Surjective φ ∧ Continuous h ∧ Function.Surjective h ∧ NuS L C P ≤ h.ker ∧ (h.ker.map (Ge L).subtype).Normal ∧
  (∀ s, j (h s) = φ s.1) ∧ (∀ c, e (algebraMap K1 _ (algebraMap K K1 c)) = algebraMap K k c) ∧
  (∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K1 Ω), (y : Ω) = s x → e y = π (φ s) (e x)) ∧
  ∀ (b : Prop) (M : IntermediateField K1 Ω) (D : Set (ValuationSubring M)) (i : Ge M →* Q), M ≤ L → Algebra.trdeg K1 M = 1 → D.Finite → (b → D = ∅) →
    i.ker = NuS M D P → (∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s) → IsCurveGroupExtension P π b
def CurveGroupOfOpenNormalSubgroup : Prop := ForallProSigmaExtensions fun p _ P K _ Q E _ _ _ _ _ _ _ j π => IsSubPadic p K → (∀ d : Q, IsOfFinOrder d → d = 1) →
  (∀ (V : OpenSubgroup Q) d, (∀ v ∈ V, d * v = v * d) → d = 1) → ∀ (R : Subgroup E) b, R.Normal → IsOpen (R : Set E) →
  (∃ x y : R.comap j, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} {1}) → IsCurveGroupExtension P (π.comp R.subtype) b → IsCurveGroupExtension P π b
def SurjectiveCurveCase (b : Prop) (S : ExtensionCondition₂) : Prop := ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => S p P K k Q E j π → HasVarietySource π ⊤ 1 → IsCurveGroupExtension P π b
def ExtensionExamplesExist (S : ExtensionCondition₂) : Prop := ∀ (q n : ℕ) (P₀ : Set ℕ), q.Prime → q ≠ 2 → q ∈ P₀ → ¬ ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => p = q → P = P₀ →
  Function.Surjective π → S p P K k Q E j π → ∀ R : Subgroup E, IsOpen (R : Set E) → HasVarietySource π R (n + 1) → R = ⊤
end ProPGrothendieck.OpenImageReduction
