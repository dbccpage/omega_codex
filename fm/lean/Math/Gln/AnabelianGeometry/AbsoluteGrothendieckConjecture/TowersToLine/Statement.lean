import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFieldStatements

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GenusZeroDataExist p
  hy : EtaExistsUnique p
  fn : FunAuxiliaryStatement p
  cl : ClassesOfPoint p
  pt : GenusZeroSectionGivesBlock p
  add : RankAdditivity p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  r1 : LevelEtaRankOne p
  ab : AbelRelationGenusZero p
  ax : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants
  res : GaussFieldAbelConverse.RestrictionStatement
  ker : GaussFieldAbelConverse.DerivationKernelConstants
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  lam : GaussPointLambdaExists p
  cap : QuotientByCuspInertia p
  bas : BasicStatement p
  h1 : GaussFieldAbelConverse.TateTwistH1VanishingCp
  o1 : SenSplittingMarkedGroup.galoisDataGivesSenOperator
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  conj : ConjugationStatement p

variable {p}
section
variable {X : Ctx p} {A : Arith X}
def OmZ (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) : Prop :=
  ∀ j, T.IsFormOfHomomorphism M.V (fun v => form (z.c j) (M.ab v)) (g j)
def Gens (T : Pre0 A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : ArithSemidirectProduct₂ A).left ∈ V ∧ (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b
def Two (T : Pre0 A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']
end
variable (p)

def PadicPowers : Prop := ∀ (X : Ctx p) (y ν : X.F), (ν ∈ Cyc y ↔ ∃ h, IsPadicPower₃ p y h ν) ∧ (IsPadicPower₃ p y 0 ν → ν = 1) ∧
    ∀ (h : ℤ_[p]) (V : Subgroup X.F) (w : X.F → ℂ_[p]), IsPadicPower₃ p y h ν → IsOpen (V : Set X.F) → ContinuousOn w V →
      (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ e : ℕ, y ^ e ∈ V → ν ∈ V →
      (e : ℂ_[p]) * w ν = GaussFieldAbelConverse.zc p h * w (y ^ e)
def CentraliserProperties : Prop := ∀ (X : Ctx p) (c : Fin X.n) (t d : X.F), d ∈ Cyc (t * X.x c * t⁻¹) → d ≠ 1 →
    (∀ k : ℕ, 0 < k → d ^ k ≠ 1) ∧ (∀ y : X.F, d ∈ Cyc y → Cyc y ≤ Cyc (t * X.x c * t⁻¹)) ∧
    ∀ f : X.F, f * d * f⁻¹ ∈ Cyc (t * X.x c * t⁻¹) → f ∈ Cyc (t * X.x c * t⁻¹)
def AlgebraicFormsSpan : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), z.Alg A →
    (∀ j, (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHomomorphisms A M.V) ∧ ∀ w ∈ WeightOneHomomorphisms A M.V,
      (M.IsFull ∨ ∀ v ∈ M.V, M.ab v = 0 → w v = 0) → ∃ a : Fin (M.d + 1) → Qb p,
        ∀ v ∈ M.V, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v)

def FiniteSetInFiniteExtension : Prop := ∀ (n : ℕ) (G : GaussField₂ p n) (S : Finset G.CC), finsetAlgebraicOver G.FF S →
    ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC), (∀ s ∈ S, s ∈ L) ∧ isLogDerivations (G.ext hL) D ∧ (∀ k, IsDer G.C' L (D k)) ∧
      ∀ a ∈ L, a ∉ G.C' → ∃ k, D k a ≠ 0
def TwistedConjugationAction : Prop := 3 ≤ p → ∀ (n : ℕ) (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (y : G.CC) (d : ℕ),
    IsOpen (U : Set (padicInertiaSubgroup p)) →
    (∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
      ∃ i j, i ≠ j ∧ G.io (chi p (u i)) * σ i y = G.io (chi p (u j)) * σ j y) → y = 0
def GeneratorsOpenStabiliser : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ Gens T V B U
def HyperplanePointGivesBlock : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    z.Alg A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₃ T.toPre0 z.G io → ∑ j, z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPt T.toPre0 M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
        ∃ e : T.E, (e : ArithSemidirectProduct₂ A).left ∈ M.V ∧ (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
          (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂ A).left)

def CuspClassMultiplicityOne : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) → ∃ (U : Subgroup X.F) (y : X.F) (M : Mod X) (z : Pt M) (α : Fin (M.d + 1) → ℂ_[p])
      (H : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set X.F) ∧ U ≤ N ∧ M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ z.Alg A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHomomorphisms A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      z.m (∑ j, z.G.θ j * z.G.io (α j)) = 1 ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
        form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j

def KeyBranchClassStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) → ∃ (M : Mod X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC),
      M.IsFull ∧ M.V ≤ N ∧ ∀ T : Pre A, Two T.toPre0 N → ∀ (O : Place (Qb p) T.KK) (v d : X.F), v ∈ M.V → d ≠ 1 →
        T.MapsPlaceTo₃ d O O → d ∈ Cyc (v * (t * X.x c * t⁻¹) * v⁻¹) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPt T.toPre0 M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧
          ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun i => ‖io i a‖) (hyperfilter ℕ) (𝓝 0)

def TowersAtCuspProperties : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), 2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    BranchedTowerGroupIsOpen A ∧ BranchedTowersHaveSameCurves A ∧ CuspGroupUniquePlace A
def GenusZeroFullTowerDegree : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    X.g = 0 → T.Full → DegF T

def GenusZeroTowerExists : Prop := ∀ (X : Ctx p) (A : Arith X), X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ T : Pre A, T.Tower ∧ T.Br

def CuspSectionTheoremReduction : Prop := In p → VisibleFormCombinationOfTowerForms p → ExistsFullTower p → CofinalFunctionField p → TowerGenusZero p → L0c p
def GenusZeroSplitTheoremOfTowers : Prop := In p → VisibleFormCombinationOfTowerForms p → ExistsFullTower p → CofinalFunctionField p → TowerGenusZero p → ReductionStatement p → GenusZeroLocalTheoremSplit p

end
end AbsoluteGrothendieck.TowerFormsPoints
