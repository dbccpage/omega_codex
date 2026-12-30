import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Defs

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  ex : GenusZeroDataExistAtEveryPrime p
  hy : EtaExistsUnique p
  fn : FunAuxiliaryStatement p
  cl : ClassesOfPointAtEveryPrime p
  pt : GenusZeroSectionGivesBlockAtEveryPrime p
  add : RankAdditivityAtEveryPrime p
  stepEx : StepsExistAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  nc : FamilyContainsLevelAtEveryPrime p
  r1 : LevelEtaRankOneAtEveryPrime p
  ab : AbelRelationGenusZeroAtEveryPrime p
  ax : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariantsAtEveryPrime
  res : GaussFieldAbelConverse.RestrictionStatement
  ker : GaussFieldAbelConverse.DerivationKernelConstants
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  lam : GaussPointLambdaExistsAtEveryPrime p
  cap : QuotientByCuspInertiaAtEveryPrime p
  bas : BasicStatementAtEveryPrime p
  h1 : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime
  o1 : SenSplittingMarkedGroup.galoisDataGivesSenOperatorAtEveryPrime
  pnt : Pnt_Cut_atEveryPrime p
  cuspCondition₂ : Cus_Cut_atEveryPrime p
  conj : ConjugationStatementAtEveryPrime p
variable {p}

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def OmZAtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) : Prop :=
  ∀ j, T.IsFormOfHomomorphism M.V (fun v => form (z.c j) (M.ab v)) (g j)

def GensAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b

def TwoAtEveryPrime (T : Pre0AtEveryPrime A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']

end
variable (p)

def PadicPowersAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (y ν : X.F), (ν ∈ Cyc y ↔ ∃ h, IsPadicPower₃ p y h ν) ∧ (IsPadicPower₃ p y 0 ν → ν = 1) ∧
    ∀ (h : ℤ_[p]) (V : Subgroup X.F) (w : X.F → ℂ_[p]), IsPadicPower₃ p y h ν → IsOpen (V : Set X.F) → ContinuousOn w V →
      (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ e : ℕ, y ^ e ∈ V → ν ∈ V →
      (e : ℂ_[p]) * w ν = GaussFieldAbelConverse.zc p h * w (y ^ e)

def CentraliserPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (c : Fin X.n) (t d : X.F), d ∈ Cyc (t * X.x c * t⁻¹) → d ≠ 1 →
    (∀ k : ℕ, 0 < k → d ^ k ≠ 1) ∧ (∀ y : X.F, d ∈ Cyc y → Cyc y ≤ Cyc (t * X.x c * t⁻¹)) ∧
    ∀ f : X.F, f * d * f⁻¹ ∈ Cyc (t * X.x c * t⁻¹) → f ∈ Cyc (t * X.x c * t⁻¹)

def AlgebraicFormsSpanAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), z.Alg A →
    (∀ j, (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) ∧ ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V,
      (M.IsFull ∨ ∀ v ∈ M.V, M.ab v = 0 → w v = 0) → ∃ a : Fin (M.d + 1) → Qb p,
        ∀ v ∈ M.V, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v)

def TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ : Prop := 2 ≤ p → ∀ (n : ℕ) (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (y : G.CC) (d : ℕ),
    IsOpen (U : Set (padicInertiaSubgroup p)) →
    (∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
      ∃ i j, i ≠ j ∧ G.io (chi p (u i)) * σ i y = G.io (chi p (u j)) * σ j y) → y = 0

def GeneratorsOpenStabiliserAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ GensAtEveryPrime T V B U

def HyperplanePointGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io → ∑ j, z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
        ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
          (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)

def CuspClassMultiplicityOneAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) → ∃ (U : Subgroup X.F) (y : X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (α : Fin (M.d + 1) → ℂ_[p])
      (H : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set X.F) ∧ U ≤ N ∧ M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ z.Alg A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHomomorphismsAtEveryPrime A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      z.m (∑ j, z.G.θ j * z.G.io (α j)) = 1 ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
        form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j

def KeyBranchClassStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) → ∃ (M : ModAtEveryPrime X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC),
      M.IsFull ∧ M.V ≤ N ∧ ∀ T : PreAtEveryPrime A, TwoAtEveryPrime T.toPre0AtEveryPrime N → ∀ (O : Place (Qb p) T.KK) (v d : X.F), v ∈ M.V → d ≠ 1 →
        T.MapsPlaceTo₃ d O O → d ∈ Cyc (v * (t * X.x c * t⁻¹) * v⁻¹) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧
          ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun i => ‖io i a‖) (hyperfilter ℕ) (𝓝 0)

def TowersAtCuspPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n), 2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    BranchedTowerGroupIsOpenAtEveryPrime A ∧ BranchedTowersHaveSameCurvesAtEveryPrime A ∧ CuspGroupUniquePlaceAtEveryPrime A

def GenusZeroFullTowerDegreeAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    X.g = 0 → T.Full → DegFAtEveryPrime T

def GenusZeroTowerExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ T : PreAtEveryPrime A, T.Tower ∧ T.Br

def CuspSectionTheoremReductionAtEveryPrime : Prop := InAtEveryPrime p → VisibleFormCombinationOfTowerFormsAtEveryPrime p → ExistsFullTowerAtEveryPrime p → CofinalFunctionFieldAtEveryPrime p → TowerGenusZeroAtEveryPrime p → L0cAtEveryPrime p

def GenusZeroSplitTheoremOfTowersAtEveryPrime : Prop := InAtEveryPrime p → VisibleFormCombinationOfTowerFormsAtEveryPrime p → ExistsFullTowerAtEveryPrime p → CofinalFunctionFieldAtEveryPrime p → TowerGenusZeroAtEveryPrime p → ReductionStatementAtEveryPrime p → GenusZeroLocalTheoremSplitAtEveryPrime p

end

end AbsoluteGrothendieck.TowerFormsPoints
