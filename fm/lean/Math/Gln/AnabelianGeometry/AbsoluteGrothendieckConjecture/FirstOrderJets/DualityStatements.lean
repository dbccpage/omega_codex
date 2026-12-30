import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance instCpCapGroup {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) : ClosedNormalSubgroupData c.F :=
  ⟨ClosedSurfaceGroupGalois.Up.L0.Rad c.x, Subgroup.is_normal_topologicalClosure _, Subgroup.isClosed_topologicalClosure _⟩

section
variable {G K : Type} [Group G] [Field K]
def lt (y : G) (m : G → K) : G → K := fun w => m (y * w)
def Crs (W : Submodule K (G → K)) (Φ : W →ₗ[K] (G → K)) : Prop :=
  ∀ (m m' : W) (y z : G), (m' : G → K) = lt y m → Φ m (y * z) - Φ m y = Φ m' z
def Cob (W : Submodule K (G → K)) (Φ : W →ₗ[K] (G → K)) (l : W →ₗ[K] K) (z : G) : Prop :=
  ∀ m m' : W, (m' : G → K) = lt z m → Φ m z = l m' - l m
def adT (T : Module.End K (G → K)) (W : Submodule K (G → K)) (hT : ∀ m ∈ W, T m ∈ W) :
    Module.End K (W →ₗ[K] (G → K)) :=
  LinearMap.llcomp K W (G → K) (G → K) T - LinearMap.lcomp K (G → K) (T.restrict hT)
def cv (c : G →₀ K) (m : G → K) : G → K := fun w => c.sum fun y a => a * m (y * w)
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F]
structure IsStableFunctionSpace (T : Module.End ℂ_[p] (F → ℂ_[p])) (W : Submodule ℂ_[p] (F → ℂ_[p])) : Prop where
  fin : FiniteDimensional ℂ_[p] W
  pol : ∃ (V : Subgroup F) (j : ℕ), V.Normal ∧ IsOpen (V : Set F) ∧ ∀ m ∈ W, m ∈ Pol p V j
  factorsThroughCuspQuotientOfMem : ∀ m ∈ W, FactorsThroughCuspQuotient m
  one : (1 : F → ℂ_[p]) ∈ W
  lft : ∀ m ∈ W, ∀ y : F, lt y m ∈ W
  rgt : ∀ m ∈ W, ∀ y : F, (fun w : F => m (w * y)) ∈ W
  inv : ∀ m ∈ W, (fun w : F => m w⁻¹) ∈ W
  st : ∀ m ∈ W, T m ∈ W
def WDr (T : Module.End ℂ_[p] (F → ℂ_[p])) (W : Submodule ℂ_[p] (F → ℂ_[p])) : Prop :=
  (∀ m ∈ W, PP T 2 m = 0) ∧ ∃ (h : ℕ) (w : Fin h → ℕ) (c : Fin h → F →₀ ℂ_[p]),
    (∀ i : Fin h, cv (c i) (1 : F → ℂ_[p]) = 0) ∧
    (∀ i : Fin h, ∀ m ∈ W, cv (c i) (T m) = T (cv (c i) m) + (w i : ℂ_[p]) • cv (c i) m) ∧
    (∀ i : Fin h, w i = 1 → ∀ m ∈ W, ∃ (l : Fin h) (m' : F → ℂ_[p]), w l = 0 ∧ m' ∈ W ∧ cv (c i) m = cv (c l) m') ∧
    ∀ m ∈ W, (∀ i : Fin h, w i = 1 → cv (c i) m = 0) → T m = 0
omit [ClosedNormalSubgroupData F] in
def DifferencesInSpace (W : Submodule ℂ_[p] (F → ℂ_[p])) : Set (F → ℂ_[p]) :=
  {f | Continuous f ∧ f 1 = 0 ∧ ∀ y : F, (fun w : F => f (w * y) - f w) ∈ W}
omit [ClosedNormalSubgroupData F] in
def CrossedHomsToDual (W : Submodule ℂ_[p] (F → ℂ_[p])) : Set (W →ₗ[ℂ_[p]] (F → ℂ_[p])) :=
  {Φ | (∀ m : W, Continuous (Φ m)) ∧ Crs W Φ}
variable {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def WW (V : Subgroup F) (D : Set (ℕ × ℕ)) : Set (F → ℂ_[p]) :=
  {m | ∀ q : F, (fun v : V => m (v * q)) ∈ BidegreeSpan p ρ V D}
end

def PrescribedDifferencesExist : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (R : ℕ) (b : Fin R → (⊤ : Subgroup F)), ProP p F →
    IsFreeProPBasis p ⊤ R b → ∀ m : Fin R → F → ℂ_[p], (∀ r : Fin R, Continuous (m r)) →
    ∃ h : F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧ ∀ (r : Fin R) (w : F), h (w * b r) - h w = m r w
def RelatorCupProductPerfect : Prop := ∀ (G K : Type) [Group G] [Field K] (g : ℕ) (α β : Fin g → G) (x : G)
    (W : Submodule K (G → K)) (Φ : W →ₗ[K] (G → K)), FiniteDimensional K W → (∀ m ∈ W, ∀ y : G, lt y m ∈ W) →
    rel α β ![x] = 1 → Crs W Φ →
    (∀ a b : Fin g → W, ∃ (c : G → W) (h : G → K),
      (∀ y z : G, (c (y * z) : G → K) = lt z (c y : G → K) + (c z : G → K)) ∧ (∀ i : Fin g, c (α i) = a i ∧ c (β i) = b i) ∧
      (∀ y z : G, h (y * z) = h y + h z + Φ (c y) z) ∧ (c x = 0 → h x = 0)) →
    ∃ l : W →ₗ[K] K, ∀ i : Fin g, Cob W Φ l (α i) ∧ Cob W Φ l (β i)
def JetSpacesBasicFacts : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → ∀ (W : Submodule ℂ_[p] (F → ℂ_[p])) (hW : IsStableFunctionSpace p T W),
    (∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = DifferencesInSpace p W) ∧
    (∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ) ∧ T f ∈ DifferencesInSpace p W ∧
      ((∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) → FactorsThroughCuspQuotient f → FactorsThroughCuspQuotient (T f))) ∧
    (∀ Φ ∈ CrossedHomsToDual p W, (∀ m : W, Φ m ∈ DifferencesInSpace p W) ∧ adT T W hW.st Φ ∈ CrossedHomsToDual p W) ∧
    ∀ f ∈ DifferencesInSpace p W, f ∈ Submodule.span ℂ_[p] {f' : F → ℂ_[p] | ∃ Φ ∈ CrossedHomsToDual p W, ∃ m : W, f' = Φ m}
def NilpotentPartMapsToPrincipal : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → Ctx p c.ρ →
    ∀ (W : Submodule ℂ_[p] (c.F → ℂ_[p])) (hW : IsStableFunctionSpace p T W) (n : ℕ), (∀ f ∈ DifferencesInSpace p W, FactorsThroughCuspQuotient f → PP T n f = 0) →
    ∀ Φ ∈ CrossedHomsToDual p W, ∀ la : ℂ_[p], Φ ∈ (adT T W hW.st).maxGenEigenspace la →
      ∃ l : W →ₗ[ℂ_[p]] ℂ_[p], ∀ z : c.F, Cob W (adT T W hW.st Φ - la • Φ) l z
def CuspProperties : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → Ctx p c.ρ →
    ∀ W : Submodule ℂ_[p] (c.F → ℂ_[p]), IsStableFunctionSpace p T W → ∀ f ∈ DifferencesInSpace p W, ∀ i : Fin c.n,
      ((fun w : c.F => T f (w * c.x i) - T f w) =
        T (fun w : c.F => f (w * c.x i) - f w) + fun w : c.F => f (w * c.x i) - f w) ∧
      ((∀ w : c.F, f (w * c.x i) = f w) → FactorsThroughCuspQuotient f)
def ClosedToFreeJetTransfer : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → Ctx p c.ρ →
    ∀ (W : Submodule ℂ_[p] (c.F → ℂ_[p])) (n : ℕ), IsStableFunctionSpace p T W → WDr p T W → (∀ m ∈ W, PP T n m = 0) →
    (∀ f ∈ DifferencesInSpace p W, FactorsThroughCuspQuotient f → PP T (n + 1) f = 0) → ∀ f ∈ DifferencesInSpace p W, PP T (n + 1) f = 0
def Adm (D : Set (ℕ × ℕ)) (b : ℕ) : Prop := b ≤ 1 ∧ IsLowerSet D ∧ (∀ d ∈ D, d.2 ≤ b) ∧
  ∃ j : ℕ, 0 < j ∧ D ⊆ TotalDegreeBelow j ∧ ∀ a : ℕ, a < j → (a, 0) ∈ D
def AnnihilatedSpaceStructure : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → Ctx p c.ρ → Tgt p c.ρ T →
    ∀ V : Subgroup c.F, V.Normal → IsOpen (V : Set c.F) → (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V → ∀ (D : Set (ℕ × ℕ)) (b : ℕ),
    Adm D b → ∃ W : Submodule ℂ_[p] (c.F → ℂ_[p]), (W : Set (c.F → ℂ_[p])) = WW p c.ρ V D ∧ IsStableFunctionSpace p T W ∧
      WDr p T W ∧ (∀ m ∈ W, PP T (b + 1) m = 0) ∧ DifferencesInSpace p W = CuspQuotientBidegreeFunctionals p c.ρ V D
def JetLiftingLemma : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → Tgt p c.ρ T →
    ∀ (D : Set (ℕ × ℕ)) (b : ℕ), Adm D b → FallingFactorialKillsQuotientBidegree p c.ρ T D (b + 2) → FallingFactorialKillsBidegree p c.ρ T D (b + 2)

def CappedGroupContext : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), Ctx p c.ρ
def FirstReductionStatement : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → J1 p B.ρ → FallingFactorialKillsQuotientBidegree p c.ρ T (TotalDegreeBelow 1) 2
section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F)
def HomologyHodgeTateZeroOne : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V →
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
    ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ →
      ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (ψ : Fin n → V → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i : Fin n, (k i = 0 ∨ k i = 1) ∧ isCyclotomicEigenHom p ρ V H (k i) (ψ i)) ∧ φ = fun u : V => ∑ i : Fin n, a i * ψ i u
def DepthThreeHypothesesOverSubgroup [IsTopologicalGroup F] : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V →
  ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h10 : H1 ≤ H0) (ρ1 : H1 →* MulAut V) (g m : ℕ) (α β : Fin g → V)
    (y : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V),
    (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) ∧ MarkedGroupHypotheses p H1 V ρ1 α β y e ∧
    (∀ i : Fin (m + 1), (y i : F) ∈ (ClosedNormalSubgroupData.N : Subgroup F)) ∧
    (∀ φ : V → ℂ_[p], Continuous φ → (∀ u v : V, φ (u * v) = φ u + φ v) → (∀ i : Fin (m + 1), φ (y i) = 0) → KillsInterCuspSubgroup V φ) ∧
    ∀ q : F, ∃ (f : H1 → V) (i : Fin (m + 1)) (v : V), Coc p ρ1 f ∧ TwistActsByCharacterPower p ρ1 f (v * y i * v⁻¹) ∧
      Near p H1 fun σ : H1 => (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q
end
def SenOperatorJetWeights : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → FallingFactorialKillsBidegree p c.ρ T (TotalDegreeBelow 1) 2 → HomologyHodgeTateZeroOne p c.ρ
def PuncturedGroupHomConditions : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p B.ρ s → (∀ k : ℤ, s k = s (1 - k)) → HomologyHodgeTateZeroOne p c.ρ → DepthThreeHypothesesOverSubgroup p c.ρ
def BaseStep₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → DepthThreeHypothesesOverSubgroup p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V → ∀ f ∈ Pol p V 3, f ∈ IntegerEigenvectorSpan T Set.univ
def OrderTwoFirstStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → DepthThreeHypothesesOverSubgroup p ρ → FallingFactorialKillsBidegree p ρ T (TotalDegreeBelow 1) 2 → FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow 2 1) 2
def DepthFourForOneGroup : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    Spd p ρ {f : V → ℂ_[p] | IsJetFunctional p ⊤ 3 f ∧ KillsWeightOneIdeal p ρ ⊤ f} →
    Spd p ρ {f : V → ℂ_[p] | Continuous f ∧ f 1 = 0 ∧ ∀ l : List V, l.length = 4 → dif l f = 0}
def OrderTwoSecondStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → DepthThreeHypothesesOverSubgroup p ρ → Tgt p ρ T →
    (∀ j : ℕ, FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow j 1) 2) → ∀ j : ℕ, FallingFactorialKillsBidegree p ρ T (D2 j 2) 3
def FinalStep : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → (∀ j : ℕ, FallingFactorialKillsBidegree p c.ρ T (TotalDegreeBelow j) (j + 1)) → UniformWeights.HasHodgeTateMetabelianJets p B.ρ
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
