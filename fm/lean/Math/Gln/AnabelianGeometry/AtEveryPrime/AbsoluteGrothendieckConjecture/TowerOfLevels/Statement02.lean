import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs02

namespace AbsoluteGrothendieck.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TwistedActionFiniteOrbitEqZeroAtEveryPrime₃ : Prop := 2 ≤ p → ∀ (n : ℕ) (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (y : G.CC) (d : ℕ),
    IsOpen (U : Set (padicInertiaSubgroup p)) →
    (∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
      ∃ i j, i ≠ j ∧ G.io (chi p (u i)) * σ i y = G.io (chi p (u j)) * σ j y) → y = 0

def SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, 2 ≤ X.n → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ N → L1.N3AtEveryPrime X V

structure InAtEveryPrime : Prop where
  ex : GenusZeroDataExistAtEveryPrime p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPointAtEveryPrime p
  stepEx : StepsExistAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  nc : FamilyContainsLevelAtEveryPrime p
  tr : TransportPreservesMultiplicityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  r1 : LevelEtaRankOneAtEveryPrime p
  ab : L1.AbelRelationAnyGenusAtEveryPrime p
  chow : L1.ChowFormAnyGenusAtEveryPrime p
  n3 : SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p
  hi : OldEtaComponentsGrowthBoundAtEveryPrime p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCuspsAtEveryPrime p
  hii : DeterminantFactorization.WeightOneFixedVectorAtEveryPrime p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  pnt : Pnt_Cut_atEveryPrime p
  cuspCondition₂ : Cus_Cut_atEveryPrime p
  perf : TowerFormsPoints.PerfectnessStatementAtEveryPrime p
  rank : TowerFormsPoints.RankFormulaAtEveryPrime p
  tw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₃ p
  finL : FiniteSetInFiniteExtension p
variable {p}

def IsEvAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω)
    (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω) : Prop :=
  (∀ φ : ContinuousPadicComplexHoms p M.V, (φ : M.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M.V 0 → 𝒴 φ = 0) ∧
    ∀ (j : Fin (M.d + 1)) (φ : ContinuousPadicComplexHoms p M.V), (∀ v : M.V, (φ : M.V → ℂ_[p]) v = form (z.c j) (M.ab v)) → 𝒴 φ = y j

def PlaceStabiliserInCuspGroupAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹)

def FinitelyManyRamifiedPlaces₂AtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Prop :=
  ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (e : T.E), (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
    ∃ O0 ∈ S, ∃ d : T.E, (d : ArithSemidirectProduct₂AtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ T.act d z ∈ O.1

def FreeAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ v ∈ Φ.V 0, (∀ l, Φ.nF l v (y l) = y l) → v = 1

def PPAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  (∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsToClass m x (fun j => τ (f m j)) →
    (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) = - (Φ.z 0).G.hy fun δ => (Φ.M 0).ab (q δ)) ∧
  ∃ x : Φ.I 0, Φ.EtaCoordinatesAtLevelZero x a a ≠ 0 ∧ ∀ i,
    (∀ j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
      - Φ.EtaCoordinatesAtLevelZero x a b * τ (f i j)) ∧
    ∀ 𝒴 : ContinuousPadicComplexHoms p (Φ.V i) →ₗ[ℂ_[p]] Φ.C 0, IsEvAtEveryPrime (Φ.z i) (fun j => τ (f i j)) 𝒴 →
      ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p (Φ.V i)), IsHom p (Φ.V i) l →
        (∀ v : Φ.V i, (φ : Φ.V i → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
        ∀ b, (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = - Φ.EtaCoordinatesAtLevelZero x a b * 𝒴 φ

def G0AtEveryPrime (X : CtxAtEveryPrime p) : Prop := 3 ≤ 2 * X.g + X.n ∧ 2 ≤ X.n ∧ NoStableNoncuspidalClass p X.ρ X.x

abbrev KapAtEveryPrime (X : CtxAtEveryPrime p) : Type 1 := (M0 : ModAtEveryPrime X) → PtAtEveryPrime M0 → ModAtEveryPrime X → ℕ
variable (p)

def WeightZeroOneDecompositionAtEveryPrime : Prop :=
  (∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull →
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ la : Fin (M.d + 1) → ℂ_[p],
      (fun v : M.V => φ v - ∑ j, la j * form (z.c j) (M.ab v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω), ∃! 𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω, IsEvAtEveryPrime z y 𝒴) ∧
    ∃ L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p], ∀ (g : ℕ) (G : GaussField₂ p g) (η : Fin M.h → G.CC),
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → G.frm c η = 0) → ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η) ∧
  ∀ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) →
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      ∀ c : ℂ_[p], (∀ u ∈ U, u • c = c) → ∃ a ∈ K, c = algebraMap (PadicAlgCl p) ℂ_[p] a

def LevelMatricesCocycleAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (S : ScAtEveryPrime A) (l : ℕ),
    (∀ e ∈ S.E0, ∀ e' ∈ S.E0, S.N l (e * e') = S.N l e * (S.N l e').map fun c => glAtEveryPrime e • c) ∧
    (∀ v ∈ S.V l, S.N l (SemidirectProduct.inl v) = 1) ∧
    (∀ e ∈ S.E0, (∀ i j, S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j) ∧
      (∀ i j, ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a) ∧
      (∀ y b, S.nv l e y (S.ι0 l b) = y (S.ι0 l b)) ∧
      ∀ y j, S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j) ∧
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
      ∀ e : ArithSemidirectProduct₂AtEveryPrime A, e.left ∈ S.V l → glAtEveryPrime e ∈ U → e ∈ S.E0 ∧ S.N l e = 1) ∧
    (∀ v, SemidirectProduct.inl v ∈ S.E0 ↔ v ∈ S.V 0) ∧ S.V (l + 1) ≤ S.V l ∧ S.V l ≤ S.V 0 ∧
    IsOpen (S.V l : Set X.F) ∧ (∀ v ∈ S.V 0, ∀ w ∈ S.V l, v * w * v⁻¹ ∈ S.V l) ∧
    (∀ v ∈ S.V 0, ∀ v' ∈ S.V 0, ∀ y, S.nF l (v * v') y = S.nF l v (S.nF l v' y)) ∧ (∀ y, S.nF l 1 y = y) ∧
    (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) ∧
    (S.M l).R - 1 = (S.V l).relIndex (S.V 0) * ((S.M 0).R - 1) ∧ l ≤ (S.V l).relIndex (S.V 0) ∧
    p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) ∧
    Function.Injective (S.ι0 l) ∧ (∀ c, ‖S.φ0 l c‖ = ‖c‖) ∧ (∀ c, S.φ0 l ((S.z 0).G.io c) = (S.z l).G.io c) ∧
    ∀ j, S.φ0 l ((S.z 0).G.θ j) = (S.z l).G.θ (S.ι0 l j)

def StableStepChainsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → z.Alg A →
    (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3AtEveryPrime X V) → ∀ κ : KapAtEveryPrime X, ∃ S : ScAtEveryPrime A, S.Big κ ∧
      (⟨S.M 0, S.z 0⟩ : Σ M : ModAtEveryPrime X, PtAtEveryPrime M) = ⟨M, z⟩

def ApproximantFamilyExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), (∀ S : ScAtEveryPrime A, ∃ Φ : FamAtEveryPrime A, Φ.toApAtEveryPrime.toScAtEveryPrime = S) ∧
    ∀ (Φ : FamAtEveryPrime A) (W : Subgroup X.F), IsOpen (W : Set X.F) → ∃ l, Φ.V l ≤ W

def PairsPermuteClassesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A) (i : ℕ), ∀ v ∈ Φ.V i,
    ∀ δ : ℕ → (Φ.z i).G.De, ∃ T, Φ.IsPair i v δ T

open Classical in
def AncestorLimitsBaseLevelAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A),
    (∀ (l : ℕ) (x : Φ.I l),
      (∀ a b, Tendsto (fun t => Φ.Y l x t (Φ.ι0 l a) b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b)))) ∧
      (∃ C : ℝ, ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, ‖Φ.Y l x t j b‖ ≤ C) ∧
      (∀ a y, Φ.PointTendsToClass l x y → y (Φ.ι0 l a) = 1 → Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a ≠ 0 ∧
        (∀ j b, Tendsto (fun t => Φ.Y l x t j b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b * y j)))) ∧
        (∀ y', Φ.PointTendsToClass l x y' → y' (Φ.ι0 l a) = 1 → y' = y) ∧ Φ.PointTendsToClass 0 (Φ.ancestorZero l x) fun j => y (Φ.ι0 l j)) ∧
      0 < Φ.m l x ∧ (∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).Cl (Φ.rep l x t)) ∧
      ∀ b : (Φ.M l).B,
        ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentModLevel₂ l (Φ.clu l x') b), Φ.m (l + 1) x' = Φ.m l x) ∧
    (∀ l, ∑ x, Φ.m l x + 1 = (Φ.M l).R) ∧
    (∀ (l : ℕ) (x' : Φ.I (l + 1)),
      (∀ j b, Tendsto (fun t => Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)) NonprincipalUltrafilter (𝓝 0)) ∧
      (∀ y', Φ.PointTendsToClass (l + 1) x' y' → Φ.PointTendsToClass l (Φ.par l x') fun j => y' ((Φ.s l).ι j)) ∧
      ∀ a y (𝒴 : ContinuousPadicComplexHoms p (Φ.V (l + 1)) →ₗ[ℂ_[p]] Φ.C 0), Φ.PointTendsToClass (l + 1) x' y → y (Φ.ι0 (l + 1) a) = 1 →
        IsEvAtEveryPrime (Φ.z (l + 1)) y 𝒴 → ∀ (i : Fin (Φ.M (l + 1)).h) (φ : ContinuousPadicComplexHoms p (Φ.V (l + 1))),
        (∀ v : Φ.V (l + 1), (φ : Φ.V (l + 1) → ℂ_[p]) v = GaussFieldAbelConverse.zc p ((Φ.M (l + 1)).ab v i)) → ∀ b,
          ‖Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l))) ∧
    Function.Injective Φ.x0 ∧ (Φ.z 0).Reps (Finset.univ.image Φ.x0) ∧
    (∀ t, Φ.zt t 0 = Φ.z 0) ∧
    ∀ x : Φ.I 0, Φ.m 0 x = (Φ.z 0).m (Φ.x0 x) ∧ (∀ t j b, Φ.Y 0 x t j b = Φ.EtaCoordinatesAtLevelZero x j b) ∧
      (∀ y, y ≠ 0 → (Φ.PointTendsToClass 0 x y ↔ (Φ.z 0).HasBlockPointAt (Φ.x0 x) y)) ∧
      ∀ a, Φ.IsEventuallyVisiblePoint 0 x a ↔ (Φ.z 0).IsVisible₂ fun j => Φ.EtaCoordinatesAtLevelZero x j a

def LimitPointPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l : ℕ),
    (∀ x : Φ.I l, Φ.IsEventuallyVisiblePoint l x a → Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.LimitsOfVisiblePoints a l, Φ.PointTendsToClass l x y) ∧
    ∀ y ∈ Φ.LimitsOfVisiblePoints a l,
      (∀ e ∈ Φ.E0, ∀ (K : Type) [Field K] [Algebra (Qb p) K] (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0),
        Φ.IsOverPadicAlgClosure τ → (∀ j, τ (f j) = y j) →
        (∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime e s))) →
        ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0 → Φ.nv l e (fun j => τ' (f j)) ∈ Φ.LimitsOfVisiblePoints a l) ∧
      Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) = 1 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      (∃ j, y (Φ.ι0 l j) ∉ (Φ.z 0).G.C') ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 ∧
      (∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧
      ∀ y' : Φ.J l → ℂ_[p], IsSpecializationOverAlgClosure p y y' → (∀ j, y' (Φ.ι0 l j) = 0) → y' = 0

open Classical in
def VisibleClassSumOnChainsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0), ∀ y0 ∈ Φ.LimitsOfVisiblePoints a 0,
    ∀ Good : Φ.I 0 → Prop,
    (∀ y, Φ.Chain a y → y 0 = y0 → ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsToClass m x (y m) → Good (Φ.ancestorZero m x)) →
    ∃ (N : ℕ) (w : Φ.I 0 → ℕ), N ≠ 0 ∧ (∀ x, w x ≠ 0 → Φ.PointTendsToClass 0 x y0 ∧ Good x) ∧ ∀ j b,
      (N : Φ.C 0) * ∑ x ∈ Finset.univ.filter (fun x => Φ.PointTendsToClass 0 x y0), (Φ.m 0 x : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero x j b =
        ∑ x, (w x : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero x j b

def OrbitCountBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0),
    (∀ l m, l ≤ m → ∀ (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0), (∀ i, f i ∈ Φ.LimitsOfVisiblePoints a m) →
      (∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) → n < (Φ.M l).R) ∧
    (∀ (l n : ℕ) (f : Fin n → ∀ m, Φ.J m → Φ.C 0), (∀ i, Φ.Chain a (f i)) →
      (∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) → n < (Φ.M l).R) ∧
    ∀ y, Φ.Chain a y → FreeAtEveryPrime Φ y → ∀ l, ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsToClass m x (y m) ∧ Φ.IsAncestorOf x l x'}.ncard < (Φ.M 0).R

def FreenessStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → FreeAtEveryPrime Φ y

def TowerPropertyAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0),
    Φ.Chain a y → FreeAtEveryPrime Φ y → ∃ (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0),
      Φ.GeneratedWithMatrixAction T f ∧ Φ.SendsGeneratorsToChain a T f τ ∧ ∀ l j, τ (f l j) = y l j

def CuspConditionAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0AtEveryPrime A, PlaceStabiliserInCuspGroupAtEveryPrime T

def TowerStabiliserGroupAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ →
    FreeAtEveryPrime Φ (fun l j => τ (f l j)) ∧ (∃ q, Φ.IsLiftingSection T τ q) ∧
    (∀ q, Φ.IsLiftingSection T τ q → ∀ l, ∃ W : Subgroup (Φ.z 0).G.De,
      (∀ σ, σ ∈ W ↔ Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V l) ∧ (Φ.z 0).G.HoldsOnOpenGaussSubgroup (· ∈ W) ∧ W.index < (Φ.M l).R ∧
      (∀ σ ∈ W, ∀ σ' ∈ W, q (σ * σ') = q σ * q σ') ∧
      ∀ (h : ℕ) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p (Φ.V l) fun v => P v i) →
        (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => P (q σ)) ∧
    ∀ (l : ℕ) (y' : Φ.J l → Φ.C 0), Spec p (fun j => τ (f l j)) y' → y' ≠ 0 →
      ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0 →
      ∃ (τ' : T.KK →+* Φ.C 0) (la : Φ.C 0), Φ.SendsGeneratorsToChain a T f τ' ∧ ∀ j, y' j = la * τ' (f l j)

def LevelTowerEtaComparisonAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
      Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ → Φ.IsLiftingSection T τ q → PPAtEveryPrime Φ a T f τ q

def RamificationLocusFiniteAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ →
      (∀ τ' q, Φ.SendsGeneratorsToChain a T f τ' → Φ.IsLiftingSection T τ' q → PPAtEveryPrime Φ a T f τ' q) → PlaceStabiliserInCuspGroupAtEveryPrime T → FinitelyManyRamifiedPlaces₂AtEveryPrime T

def TowerFieldIsUnionOfCurveFieldsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : PreAtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F), Φ.GeneratedWithMatrixAction T.toPre0AtEveryPrime f →
    Φ.SendsGeneratorsToChain a T.toPre0AtEveryPrime f τ → Φ.IsLiftingSection T.toPre0AtEveryPrime τ q → PPAtEveryPrime Φ a T.toPre0AtEveryPrime f τ q → T.Tower

end

end AbsoluteGrothendieck.LevelTower
