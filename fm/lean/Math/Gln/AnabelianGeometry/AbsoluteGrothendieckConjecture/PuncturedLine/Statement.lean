import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Defs

namespace AbsoluteGrothendieck.PuncturedLineGroup
open NumberField IsDedekindDomain AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights Polynomial
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat Val)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ IsPlaceOverPoint AtI Ine Geo ClosedCyclicSubgroup₂ Eps Pre0 IsCyclotomicMarking Dcl Full Imm Gam)
open AbsoluteGrothendieck.GenusZeroProLGluing (Can CanI Out IsEmbeddingOverBase IsMarkedMapWithInfinity)
noncomputable section

def AnalyticStatement : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [FiniteDimensional (RatFunc ℂ) L]
    [IsGalois (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L] (m : ℕ) (a : Fin m → ℂ),
    Function.Injective a →
    (∀ (c : ℂ) (V : Place ℂ L) (δ : L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, a i ≠ c) → LiesOver V (X - C c) →
      CurveFundamentalGroupGenerators.Keeps δ V → δ = 1) →
    ∃ g : Fin m → (L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, ∃ V : Place ℂ L, LiesOver V (X - C (a i)) ∧ CurveFundamentalGroupGenerators.Keeps (g i) V) ∧
      Subgroup.closure (Set.range g) = ⊤ ∧ ∃ V : Place ℂ L, LiesOverInfty V ∧ CurveFundamentalGroupGenerators.Keeps (List.ofFn g).prod V
def GroupProperty : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K),
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (π : Geo K Ω →* F), Grp K y π
def FreenessStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : Geo K Ω →* F),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → Grp K y π →
    ∃ δ : Fin m → Geo K Ω, (∀ c : Fin m, ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧
      Ine K O (δ c : Ω ≃ₐ[RatFunc K] Ω)) ∧ ProfiniteSurfaceGroupLocal.FreeAll (fun c : Fin m => π (δ c))
def MarkingTheorem : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : Geo K Ω →* F),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → Grp K y π →
    ∃ (ζ : ℕ+ → Ω) (ν : Fin (m + 1) → Geo K Ω), Sys ζ ∧ AreCanonicalGenerators K y ζ ν ∧
      ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 (fun c : Fin (m + 1) => π (ν c))
def DescentTheorem : Prop := ∀ (k : Type) [Field k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (K : Type) [Field K] [Algebra k K] (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω']
    [IsAlgClosure (RatFunc K) Ω'] (ι' : Kb k →+* Ω') (m : ℕ) (y : Fin m → k),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → IsEmbeddingOverBase k ι → IsEmbeddingOverBase K ι' →
    ∃ (J : Ω →+* Ω') (res : (Ω' ≃ₐ[RatFunc K] Ω') →* (Ω ≃ₐ[RatFunc k] Ω)), IsRestrictionAlongEmbedding ι ι' J res ∧ RestrictionRespectsInertia ι ι' J res ∧
      ∀ γ ∈ Geo K Ω', FixesMaximalUnramifiedOutside k y (res γ) ↔ FixesMaximalUnramifiedOutside K (fun c : Fin m => algebraMap k K (y c)) γ
def LineGroupIsMarkedExtension : Prop := ∀ (k : Type) [Field k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → k), Cardinal.mk k ≤ Cardinal.continuum → Function.Injective y → IsEmbeddingOverBase k ι →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k)
      (ε : ℕ+ → Kb k) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), IsMarkedUnramifiedLineGroup pr ε x y ι π ∧
      Eps ε ∧ Continuous pr ∧ Function.Surjective pr ∧ Pre0 pr.ker x ∧ IsCyclotomicMarking pr x
def LocalTheoremConverse (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ProfiniteSurfaceGroupLocal.PreAll α β x → ProfiniteSurfaceGroupLocal.MkAll p π x → ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac →
    (∀ U : Subgroup π.ker, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U → ProfiniteSurfaceGroupLocal.QuotientIsMarkedExtension p π x U) ∧
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ ProfiniteSurfaceGroupLocal.HypW p π x U
def PadicInstanceOfLocalHypotheses (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (RatFunc ℚ_[p]) Ω] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
    [IsAlgClosure (RatFunc ℚ_[p]) Ω] (ι0 : Qb p →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → ℚ_[p]), Function.Injective y →
    (∀ c : ℚ_[p], ι0 (algebraMap ℚ_[p] (Qb p) c) = algebraMap ℚ_[p] Ω c) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π0 : E →* (⊤ : Subgroup (padicAbsGaloisGroup p)))
      (x : Fin (m + 3) → π0.ker) (ζ : ℕ+ → Ω) (φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E), IsMarkedLineQuotient p π0 x y ι0 ζ φ ∧
      (∀ γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω, φ γ = 1 ↔ FixesMaximalUnramifiedOutside ℚ_[p] y γ) ∧ Continuous π0 ∧ Function.Surjective π0 ∧
      ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 x ∧ ProfiniteSurfaceGroupLocal.MkAll p π0 x ∧
      ∀ N : Subgroup π0.ker, IsOpen (N : Set π0.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π0 U ∧ ProfiniteSurfaceGroupLocal.HypW p π0 x U
def PuncturedLineGlobalHypotheses : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → k) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k)
    (ε : ℕ+ → Kb k) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), Function.Injective y →
    IsMarkedUnramifiedLineGroup pr ε x y ι π → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    (∃ d : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d ∧ ∀ i j : Fin (m + 2), i < j → Val (d i j)) ∧
    ∀ v : HeightOneSpectrum (𝓞 k), ∃ z : Fin (m + 2) → v.adicCompletion k, Function.Injective z ∧
      Full pr ε x (v.adicCompletion k) z ∧ IsMarkedMapWithInfinity pr ε x (v.adicCompletion k) z
def PuncturedLineDegreeOneHypotheses (p : ℕ) [Fact p.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → k) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k)
    (ε : ℕ+ → Kb k) (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E) [Algebra k ℚ_[p]]
    (v : HeightOneSpectrum (𝓞 k)), Function.Injective y →
    IsMarkedUnramifiedLineGroup pr ε x y ι π → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    p ≠ 2 → Imm v ℚ_[p] Padic.mulValuation → Ideal.absNorm v.asIdeal = p → ProLQuotientsDensityOne.IsAdmissibleDegreeOnePlace pr ε x v p

def Glue_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), CurveFundamentalGroupGenerators.Setup ρ x D → (∀ d ∈ D, ∀ d' ∈ D, d.re = d'.re → d = d') →
    ∃ (l : List ℂ) (g : ℂ → G) (s : ℂ → (R →ₐ[ℂ] ℂ)), l.Nodup ∧ (∀ d : ℂ, d ∈ l ↔ d ∈ D) ∧
      (∀ d ∈ D, CurveFundamentalGroupGenerators.Loop ρ x d (g d)) ∧ CurveFundamentalGroupGenerators.IsHolomorphicSectionModSubgroup ρ x (Subgroup.closure (g '' (D : Set ℂ))) (D : Set ℂ)ᶜ s ∧
      IsLargeCircleMonodromy ρ x (l.map g).prod
def LargeCircleInertiaAtInfinity : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [FiniteDimensional (RatFunc ℂ) L]
    [IsGalois (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
    (R : Subalgebra ℂ L) (ρ : (L ≃ₐ[RatFunc ℂ] L) →* (R ≃ₐ[ℂ] R)) (x : R) (c : ℂ) (D : Finset ℂ)
    (g : L ≃ₐ[RatFunc ℂ] L), c ≠ 0 → (x : L) = c • algebraMap (RatFunc ℂ) L RatFunc.X →
    (∀ (h : L ≃ₐ[RatFunc ℂ] L) (f : R), (ρ h f : L) = h f) → (∀ z : L, ∃ a b : R, b ≠ 0 ∧ z * b = a) →
    CurveFundamentalGroupGenerators.Setup ρ x D → IsLargeCircleMonodromy ρ x g → ∃ V : Place ℂ L, LiesOverInfty V ∧ CurveFundamentalGroupGenerators.Keeps g V
def Hur_Cut : Prop := ∀ (ι G : Type) [Group G] (l l' : List ι) (g : ι → G), l.Nodup → l.Perm l' →
    ∃ g' : ι → G, (∀ i : ι, IsConj (g i) (g' i)) ∧ (l'.map g').prod = (l.map g).prod ∧
      Subgroup.closure (g' '' {i : ι | i ∈ l}) = Subgroup.closure (g '' {i : ι | i ∈ l})
def ComplexGeneratorTuple : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
    [IsAlgClosure (RatFunc ℂ) Ω] (m : ℕ) (y : Fin m → ℂ), Function.Injective y →
    ∃ δ : Fin (m + 1) → Geo ℂ Ω, IsInertiaGeneratingTuple ℂ y δ
def ComplexQuotients : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
    [IsAlgClosure (RatFunc ℂ) Ω] (m : ℕ) (y : Fin m → ℂ), Function.Injective y → Quo ℂ Ω y
def Dn_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (Ω0 : Subfield Ω) (T : Finset (Geo K Ω)), IsAlgClosed Ω0 → algebraMap (RatFunc K) Ω RatFunc.X ∈ Ω0 →
    (∀ c : Fin m, algebraMap K Ω (y c) ∈ Ω0) →
    (∀ V : Subgroup (Geo K Ω), Adm K y V → Subgroup.closure (T : Set (Geo K Ω)) ⊔ V = ⊤) →
    ∀ V : Subgroup (Geo K Ω), Adm K y V → ∀ γ : Geo K Ω, (∀ z ∈ Ω0, (γ : Ω ≃ₐ[RatFunc K] Ω) z = z) → γ ∈ V
def Emb_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K], Cardinal.mk K ≤ Cardinal.continuum → Nonempty (K →+* ℂ)
def Res_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (K : Type) [Field K] [Algebra k K] (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω']
    [IsAlgClosure (RatFunc K) Ω'] (ι' : Kb k →+* Ω'), IsEmbeddingOverBase k ι → IsEmbeddingOverBase K ι' →
    ∃ (J : Ω →+* Ω') (res : (Ω' ≃ₐ[RatFunc K] Ω') →* (Ω ≃ₐ[RatFunc k] Ω)), IsRestrictionAlongEmbedding ι ι' J res ∧ RestrictionRespectsInertia ι ι' J res
def Nu_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (δ : Fin (m + 1) → Geo K Ω), Function.Injective y → IsInertiaGeneratingTuple K y δ →
    ∃ (ζ : ℕ+ → Ω) (ν : Fin (m + 1) → Geo K Ω), Sys ζ ∧ IsInertiaGeneratingTuple K y ν ∧ AreCanonicalGenerators K y ζ ν
def GeneratorsAndQuotients : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y →
    (∃ δ : Fin (m + 1) → Geo K Ω, IsInertiaGeneratingTuple K y δ) ∧ Quo K Ω y
def Cnt_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (e : Fin m → F),
    (Subgroup.closure (Set.range e)).topologicalClosure = ⊤ →
    (∀ (G : Type) [Group G] [Finite G] (g : Fin m → G), Subgroup.closure (Set.range g) = ⊤ →
      ∃ q : F →* G, IsLocallyConstant q ∧ Function.Surjective q) → ProfiniteSurfaceGroupLocal.FreeAll e
def BranchCycleArgument₂ : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ζ : ℕ+ → Ω)
    (ν τ : Ω ≃ₐ[RatFunc K] Ω), Sys ζ → ((∃ a : K, Can K ζ (algebraMap K Ω a) ν) ∨ CanI K ζ ν) →
    ∃ g ∈ Geo K Ω, ∀ M a : ℕ, 0 < M → (∀ s : Ω, s ^ M = 1 → τ s = s ^ a) →
      (g * τ) * ν * (g * τ)⁻¹ * (ν ^ a)⁻¹ ∈ ClosedCyclicSubgroup₂ (ν ^ M)
variable (p : ℕ) [Fact p.Prime]
def ProPTowerIsCurveTower : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x →
    (∀ e : E, ProfiniteSurfaceGroupLocal.PreservesCuspClasses₂ x (MulAut.conjNormal e)) → ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac → CrossedProductExtension.IsCurveE p π.ker.subtype π x g
def At_Cut : Prop := ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π0 : E →* (⊤ : Subgroup (padicAbsGaloisGroup p)))
    (m : ℕ) (x : Fin (m + 1) → π0.ker) (y : Fin m → ℚ_[p]) (Ω : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (RatFunc ℚ_[p]) Ω] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
    [IsAlgClosure (RatFunc ℚ_[p]) Ω] (ι0 : Qb p →+* Ω) (ζ : ℕ+ → Ω)
    (φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E), Function.Injective y → IsMarkedLineQuotient p π0 x y ι0 ζ φ →
    ∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : E →* RingAut KK) (j : KK →+* Ω),
      ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π0 ⊥ x 0 ac ∧ (∀ s : Qb p, j (algebraMap (Qb p) KK s) = ι0 s) ∧
      (∀ (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (z : KK), j (ac (φ γ) z) = γ (j z)) ∧
      ∀ w : Ω, (∀ γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω, φ γ = 1 → γ w = w) → ∃ z : KK, j z = w
def LineWeightOneCharacters : Prop := p ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k)
    (ε : ℕ+ → Kb k) (m : ℕ) (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p)
    (x' : Fin (m + 3) → (ProLQuotientsDensityOne.prT pr p ι).ker) (y : Fin (m + 2) → ℚ_[p]) (Ω : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (RatFunc ℚ_[p]) Ω] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
    [IsAlgClosure (RatFunc ℚ_[p]) Ω] (ι0 : Qb p →+* Ω)
    (φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* Gam pr p ι), Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x →
    IsCyclotomicMarking pr x → (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    ProLQuotientsDensityOne.Same pr x p ι x' → Function.Injective y →
    IsMarkedLineQuotient p (ProLQuotientsDensityOne.prT pr p ι) x' y ι0 (fun M : ℕ+ => ι0 (ι (ε M))) φ → ∀ M : ℕ+, ProLQuotientsDensityOne.ThreeCuspCharactersOccur pr ε x p ι M

end
end AbsoluteGrothendieck.PuncturedLineGroup
