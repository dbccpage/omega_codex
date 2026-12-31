import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion IntermediateField
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (O : Subgroup Q)
def CommonHomKernel (Λ : Set (Q → ℂ_[p])) : Set Q := {u ∈ O | ∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = 0}
variable (p) in
def L0 {h : ℕ} (x : Ix h → Q) : Subalgebra ℂ_[p] (CharacterSpace₂ p O → ℂ_[p]) := Algebra.adjoin _ {φ | ∃ i j, ∃ u ∈ O, φ = (fun ψ => kc O x i ψ.1 j u) ∨ φ = fun ψ => ψ.1 u}
variable (p) in
def IsProportionalOnHoms (u v : Q) : Prop := ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → l u * m v = l v * m u
variable (p) in
def IsSeenByHom (u : Q) : Prop := u ∈ O ∧ ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l ∧ l u ≠ 0
end
def VanishingOnSubdisc : Prop := AZ' fun p _ _ O _ _ => ∀ Λ l θ (φ : CharacterSpace₂ p O → ℂ_[p]), IsBoundedHom O l → θ < 1 → IsAnalyticAlongLineWithGrowth l θ φ → (∀ u ∈ CommonHomKernel (p := p) O Λ, l u = 0) → (∀ ζ, Tr ζ → (∀ u ∈ CommonHomKernel O Λ, ζ.1 u = 1) → φ ζ = 0) →
  ∀ n z ψ, IsExponentialOnLine l n z ψ → (∀ u ∈ CommonHomKernel O Λ, ψ.1 u = 1) → φ ψ = 0
def CoefficientsAtOnePolynomial : Prop := AZ' fun p _ _ O h x => ∀ φ ∈ L0 p O x, ∀ k, ∃ g : MvPolynomial (Ix h) ℂ_[p], ∀ l (ψ : CharacterSpace₂ p O) f, IsBoundedHom O l → (∀ u ∈ O, ψ.1 u = 1) → IsGermAt l ψ φ f → coeff k f = MvPolynomial.eval (l ∘ x) g
def FinitelyManyWalls : Prop := AZ' fun p _ Y O h x => ∀ r i (e : Fin r → Ix h) (N : Set (MulAut Y.Q)) ζ (y : ℕ → Y.Q), EnumeratesComplementOfPair₂ i e → MatricesSpanTop (p := p) O x i e N ζ → (∀ n ∈ N, IsTrivialOnHoms p O n) →
  (∀ k, IsSeenByHom p O (y k) ∧ ∀ n ∈ N, ∃ q, q * n (y k) * q⁻¹ ∈ (Subgroup.zpowers (y k)).topologicalClosure) → ∃ k m, k ≠ m ∧ IsProportionalOnHoms p O (y k) (y m)
def GoodLayersCofinal₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q), A.IsProPGroupOfCurve₂ → (∀ V, ¬ A.IsCuspPlace V) → ∀ N : Subgroup (MulAut Y.Q), (∀ n ∈ N, Continuous n) → A.AutomorphismSubgroupCondition₂ ⊥ N → MulAut.conj.range.relIndex N = 0 →
  ∀ U : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, O ≤ U ∧ SubgroupLayerCondition O.toSubgroup ∧ CurveLayerCondition A O.toSubgroup ∧ ∃ n ∈ N, IsTrivialOnHoms p O.toSubgroup n ∧ ¬ ActsByScalars p O.toSubgroup n
def Y0 : Prop := AT' fun p _ _ Y A O _ _ => CurveLayerCondition A O → ∀ y, IsSeenByHom p O y → ∃ (N : OpenNormalSubgroup Y.Q) (k : ℕ) (l : _), y ^ k ∈ N ∧ A.HasWeight₂ N.toSubgroup 1 l ∧ l (y ^ k) ≠ 0
def DW' : Prop := AT' fun p _ _ _ A O h x => ∃ (M : Matrix (Ix h) (Ix h) (AnalyticFunctionAlgebra₂ p O)) (δ : AnalyticFunctionAlgebra₂ p O), (∀ ζ, Tr ζ → δ.1 ζ ≠ 0 → ∀ V i, (M.map (·.1 ζ) *ᵥ fun j => A.bz ζ.1⁻¹ (kc O x i ζ.1⁻¹ j) V) ∈ A.KernelCocycleValues O x ζ.1) ∧
  ∀ ψ : CharacterSpace₂ p O, (∀ u ∈ O, ψ.1 u = 1) → M.map (·.1 ψ) = 1 ∧ δ.1 ψ ≠ 0
def G1 : Prop := AT' fun p _ X _ A O _ _ => ∀ (lam : X.Ω →ₗ[Qb p] Qb p), ∀ s ∈ A.J, A.π s ∉ O → (∀ G, A.Lw O G → lam G = 0 → lam (s G) = 0) → ∃ G, A.Gd O G ∧ lam G = 0
def Y1 : Prop := AT' fun p _ X Y A O _ _ => ∀ y G l, IsSeenByHom p O y → A.Gd O G → NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (∀ V, A.bz 1 l V = X.ev V G) → l y = 0 →
  ∃ (N : OpenNormalSubgroup Y.Q) (k : ℕ) (m : _), y ^ k ∈ N ∧ NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 m ∧ A.bz 1 m = 0 ∧ m (y ^ k) ≠ 0
def AxSenTateInvariants : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : OpenSubgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p)) (b : ℂ_[p]), (∀ σ ∈ U, σ • b = b) → ∃ a : PadicAlgCl p, b = a
def StableClassOverGaloisExtension : Prop := AW' fun p _ _ Ω _ _ _ L C => C = ∅ → HasInfiniteOuterImage₂ {p} L C → ∀ (U : OpenSubgroup (Ω ≃ₐ[L] Ω)), ∀ x ∈ ProPGrothendieck.Ge L, (∀ s ∈ U, ∃ t ∈ ProPGrothendieck.Ge L,
  t * s * x * (t * s)⁻¹ ∈ (Subgroup.zpowers x ⊔ (NuS L C {p}).map (ProPGrothendieck.Ge L).subtype).topologicalClosure) → x ∈ (NuS L C {p}).map (ProPGrothendieck.Ge L).subtype
def N3' : Prop := ForAllBirationalOpenMaps fun p P K _ _ _ _ L N g => Algebra.trdeg K L = 1 → N = MaximalProPKernel L P → HasTripodInfiniteImage {p} K ∨ P = Set.univ ∧ MissesAlgebraicNumber K → g
def ProjectivelyMultiplicativeMap : Prop := ∀ (k F G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field G] [Algebra k F] [Algebra k G] (φ : F → G), (∀ x (a b : k), φ (a • x + algebraMap k F b) = a • φ x + algebraMap k G b) →
  (∀ x, φ x ∈ (algebraMap k G).range → x ∈ (algebraMap k F).range) → (∀ x y, ∃ c : kˣ, φ (x * y) = c • (φ x * φ y)) → ∀ x y, φ (x + y) = φ x + φ y ∧ φ (x * y) = φ x * φ y
def ConstantOfAllPPowerRoots : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], 1 < p → (⊤ : IntermediateField k F).FG → ∀ x : F, (∀ n, ∃ y, y ^ p ^ n = x) → IsAlgebraic k x
def InfiniteImageExamples : Prop := (¬ ForAllEquivariantMaps fun _ c i _ => c → ¬ i) ∧ (¬ ForAllEquivariantMaps fun _ c i _ => i → c) ∧ (¬ ForAllCentralizersOfCurves fun _ c i _ => c → ¬ i) ∧ (¬ ForAllCentralizersOfCurves fun _ c i _ => i → c) ∧
  (¬ AV' fun _ P _ c _ i m _ => P = Set.univ → i → m → c) ∧ (¬ ForAllOuterActionKernels fun _ _ _ _ c => c) ∧ ¬ AX' fun _ c _ => c
def OfY : Prop := (CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ KoszulCocycleRows ∧ KernelValuesFinrank) → VanishingOnSubdisc ∧ CoefficientsAtOnePolynomial ∧ G1 ∧ (VanishingOnSubdisc → CoefficientsAtOnePolynomial → FinitelyManyWalls) ∧ (FourZerosIndependent → LKg → RankTwoKernelComparison → MapOfPreservedKernels → AutomorphismSubgroupStatement → EQ' → GoodLayerNormalisedGroup → GoodLayersCofinal₂) ∧ (VanishingOnSubdisc → L1 → StableSubspacesSplitAlongLines → Y0) ∧ (KernelIsotropy → PairingMatrixExists → DW') ∧ (VanishingOnSubdisc → BB → DW' → Y1) ∧
  (ProperPointwiseDichotomy → FinitelyManyWalls → GoodLayersCofinal₂ → Y0 → G1 → Y1 → AxSenTateInvariants → NoStableCyclicSubgroupClass) ∧ (SubPadicGaloisFieldClass → TrivialCentraliserInfiniteImageUp → (GroupInvariantUnderConstantChange → NoStableCyclicSubgroupClass → StableClassOverGaloisExtension) ∧ (GroupInvariantUnderConstantChange → StableClassOverGaloisExtension → NN → BirationalMapToCompleteCurve) ∧ (HyperbolicInfiniteImageOfTripod → InfiniteImageOfUnitEquation → IL' → BirationalMapToCompleteCurve → N3') ∧ (N3' → ProjectivelyMultiplicativeMap → ConstantOfAllPPowerRoots → N4))
end ProPGrothendieck.HyperbolicCurves
