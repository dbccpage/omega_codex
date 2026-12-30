import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements

namespace AbsoluteGrothendieck.W83
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  w : TowerFormsPoints.InAtEveryPrime p
  emb : L0.EmbeddingStatement p
  base : L0.LeafBaseOverGaussFieldAtEveryPrime p
  ons : RestrictionToSigmaRingHom p
  jet : ThetaEigenvalueOnJetsAtEveryPrime p
  dual : ClassDualityAtEveryPrime p
  sx : ConstantClassPlane.ConstantClassBaseExistsAtEveryPrime p
  lft : ConstantClassPlane.Lft_Cut_atEveryPrime p
  e91 : CofinalFunctionFieldAtEveryPrime p
  genG : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], ClassGroupPTorsion.QuotientBoundByGenus p (Qb p) M
  clo : W80.ClosedFormWeightSeparationAtEveryPrime p
  vis : W80.EveryPointVisibleAtEveryPrime p
  ptY : W80.EigensectionValuesAtZeroAtEveryPrime p
  abelRelationAnyGenus₂ : AbelRelationAnyGenusAtEveryPrime p

def TowerGenusLeAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)], AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    T.Full → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g

def CurveOfGenusBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    2 ≤ X.n → T.Full → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 X.x X.g

def GenusBoundMainStatementAtEveryPrime : Prop := InAtEveryPrime p → TowerHasBranchPointAtEveryPrime p → ExistsFullTowerAtEveryPrime p → L1cAtEveryPrime p
variable {p}

def T3AtEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) : Prop := ∃ (c : Fin 3 → Fin X.n) (t : Fin 3 → X.F),
    ∀ i j : Fin 3, c i = c j → (∃ v ∈ V, ∃ s ∈ Cyc (X.x (c i)), t j = v * t i * s) → i = j

def RepresentsCuspsAtEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) {N : ℕ} (c : Fin N → Fin X.n) (t : Fin N → X.F) : Prop :=
  ∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s

def FixAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set X.F := {m | ∀ a ∈ T.CoverFunctionField V, T.a m a = a}

def BigAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop := ∀ a ∈ T.M ⊤, a ∈ T.CoverFunctionField V

def IsPointOnHyperplaneAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK)
    (io : T.KK →+* z.G.CC) : Prop := IsEmbeddingOverAlgClosure₃AtEveryPrime T z.G io ∧ ∑ j, z.G.θ j * io (g j) = 0

open Classical in
def wAtAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC) : ℕ :=
  ∑ x ∈ XX.filter (fun x => z.HasBlockPointAt x y), z.m x

def yCAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (w : Fin M.R → PowerSeries z.G.CC) (j : Fin (M.d + 1)) : z.G.CC :=
  z.G.frm (z.c j) (yBAtEveryPrime z w)

def cuSAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Submodule z.G.CC (Fin (M.d + 1) → z.G.CC) :=
  Submodule.span z.G.CC {v | ∃ y ∈ M.V, y ∈ Cusp X.x ∧ v = fun j => z.G.io (form (z.c j) (M.ab y))}

def HasSingleClassMultiplicityOneAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK)
    (io : T.KK →+* z.G.CC) (x : z.G.CC) : Prop :=
  M.IsFull ∧ z.Level ∧ z.Alg A ∧ T3AtEveryPrime X M.V ∧ BigAtEveryPrime T M.V ∧ FixAtEveryPrime T M.V ⊆ M.V ∧ OmZAtEveryPrime T z g ∧ g ≠ 0 ∧ IsPointOnHyperplaneAtEveryPrime T z g io ∧ z.m x = 1 ∧
    ∀ x', z.Cl x' → z.HasBlockPointAt x' (fun j => io (g j)) → Eqv z.β x x'

def DatAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  M.IsFull ∧ z.Alg A ∧ OmZAtEveryPrime T z g ∧ g ≠ 0 ∧ GensAtEveryPrime T M.V B U ∧ z.Grp U
variable (p)

def T3_Cut_atEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, (2 ≤ X.n → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ T3AtEveryPrime X N) ∧
    ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → T3AtEveryPrime X V → N3AtEveryPrime X V ∧ (∀ V' ≤ V, T3AtEveryPrime X V') ∧
      ∀ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F), RepresentsCuspsAtEveryPrime X V c t → 3 ≤ N

def Fix_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), 2 ≤ X.n → T.Full →
    IsOpen (V : Set X.F) → T3AtEveryPrime X V → (V : Set X.F) ⊆ FixAtEveryPrime T.toPre0AtEveryPrime V ∧ (∃ N : Subgroup X.F, (N : Set X.F) = FixAtEveryPrime T.toPre0AtEveryPrime V) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → T.CoverFunctionField V ≤ T.CoverFunctionField V') ∧ TwoAtEveryPrime T.toPre0AtEveryPrime V ∧
      (∀ (Ω : Type) [Field Ω] (io io' : T.KK →+* Ω), BigAtEveryPrime T.toPre0AtEveryPrime V → (∀ a ∈ T.CoverFunctionField V, io' a = io a) →
        ∃ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime V, ∀ a, io' a = io (T.a m a)) ∧
      ∀ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime V, (∀ g ∈ T.Frm V, T.a m g = g) ∧
        ∀ (c : Fin X.n) (t : X.F), ∃ v ∈ V, ∃ i ∈ Cyc (t * X.x c * t⁻¹), m = v * i

def TowerRiemannHurwitzAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (N : ℕ)
    (c : Fin N → Fin X.n) (t : Fin N → X.F), T.Full → IsOpen (V : Set X.F) → RepresentsCuspsAtEveryPrime X V c t →
    2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) : ℤ) - 2 + N = V.index * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 2 + X.n)

def CuspClassesSpanDimAndRelationsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK)
    (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F), T.Full → M.IsFull → z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g →
    RepresentsCuspsAtEveryPrime X M.V c t → N ≤ Module.finrank z.G.CC (cuSAtEveryPrime z) + 1 ∧ ∀ v ∈ cuSAtEveryPrime z, ∀ a : Fin (M.d + 1) → Qb p,
      ∑ j, a j • g j = 0 → ∑ j, z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * v j = 0

def At_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F),
    z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q →
    z.HasBlockPointAt x (fun j => io (g j)) ∧ (∃ j k, z.E x j k ≠ 0) ∧
    ∀ (io' : T.KK →+* z.G.CC) (x' : z.G.CC) (q' : z.G.De → X.F), IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q' →
      (∀ j, io' (g j) = io (g j)) → io' T.x = io T.x → z.eta x' = z.eta x

def ExistsSingleClassLevelAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → T.Full → ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (x : z.G.CC),
      HasSingleClassMultiplicityOneAtEveryPrime T.toPre0AtEveryPrime z g io x

def Dis_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (k : ℕ) (z : PtAtEveryPrime M')
    (g : Fin (M'.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io io' : T.KK →+* z.G.CC)
    (x x' : z.G.CC) (q q' : z.G.De → X.F), 2 ≤ X.n → T.Full → T3AtEveryPrime X M.V → BigAtEveryPrime T.toPre0AtEveryPrime M.V →
    FixAtEveryPrime T.toPre0AtEveryPrime M.V ⊆ M.V → M.IsModPowerKernel k M'.V →
    DatAtEveryPrime T.toPre0AtEveryPrime z g B U → IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io → IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io' → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q →
    IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q' → Eqv z.β x x' → ∀ a ∈ T.M M'.V, io' a = io a

def First_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (x : z.G.CC) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) (g' : ℕ → Fin (M'.d + 1) → T.KK) (W : Subgroup X.F), 2 ≤ X.n → T.Full →
    HasSingleClassMultiplicityOneAtEveryPrime T.toPre0AtEveryPrime z g io x → (∀ N, DatAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) B U) → (W : Set X.F) = FixAtEveryPrime T.toPre0AtEveryPrime M'.V →
    ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ (io' : T.KK →+* z'.G.CC) (x' : z'.G.CC) (q' : z'.G.De → X.F),
      IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) io' ∧ IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U io' x' q' ∧
      (∀ XX, (s.pt N).Reps XX → wAtAtEveryPrime (s.pt N) XX (fun j => io' (g' N j)) ≤ M'.V.relIndex W) ∧
      ∀ x'', (s.pt N).Cl x'' → (s.pt N).HasBlockPointAt x'' (fun j => io' (g' N j)) → (s.pt N).eta x'' = (s.pt N).eta x'

def Trf_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io io' : T.KK →+* z.G.CC) (x x' : z.G.CC) (q q' : z.G.De → X.F)
    (XX : Finset z.G.CC) (w : ℕ), NoStableNoncuspidalClass p X.ρ X.x → N3AtEveryPrime X M.V → z.Level → DatAtEveryPrime T.toPre0AtEveryPrime z g B U →
    IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io → IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io' → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q' →
    z.Reps XX → w ≠ 0 → (∀ i k, z.etaAt XX (fun j => io (g j)) i k = w * z.eta x i k) →
    ∀ i k, z.etaAt XX (fun j => io' (g j)) i k = w * z.eta x' i k

def Wt_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∃ k0 : ℕ,
    ∀ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      ∀ (XX : Finset z'.G.CC) (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC) (w : ℕ), (s.pt N).Reps XX →
        (s.pt N).Cl x' → (s.pt N).HasBlockPointAt x' y → w < M'.R →
        (∀ i k, (s.pt N).etaAt XX y i k = w * (s.pt N).eta x' i k) → wAtAtEveryPrime (s.pt N) XX y = w

def One_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → T.Full → ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK)
      (U : Subgroup (padicInertiaSubgroup p)), T3AtEveryPrime X M.V ∧ DatAtEveryPrime T.toPre0AtEveryPrime z g B U ∧
      ∀ io x q, IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q → z.m x = 1 ∧
        ∀ io' x' q', IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io' → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q' → Eqv z.β x x' →
          ∀ a ∈ T.M M.V, io' a = io a

def W1_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → ∃ E1 : Submodule z.G.CC (Fin M.R → z.G.CC),
    (∀ x, ∀ w ∈ z.K x, W72.ev0 w ∈ E1) ∧
    (∀ y ∈ M.V, y ∈ Cusp X.x → W72.ev0 (fun r => onZ z.G.io z.β (M.D y r)) ∈ E1) ∧
    (∀ y ∈ M.V, ∀ j, yCAtEveryPrime z (fun r => onZ z.G.io z.β (M.D y r)) j = z.G.io (form (z.c j) (M.ab y))) ∧
    ∀ v ∈ E1, (∀ j, z.G.frm (z.c j) (fun i => ∑ r, v r * z.G.zp (M.ab (M.b r) i)) = 0) → v = 0

def KernelOrthogonalToCuspSpanAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (d : ℕ) (x : Fin d → z.G.CC)
    (w : Fin d → Fin M.R → PowerSeries z.G.CC), M.IsFull → M.Perfect → (∀ i i', Eqv z.β (x i) (x i') → i = i') →
    (∀ i, z.m (x i) = 1 ∧ w i ∈ z.K (x i) ∧ w i ≠ 0) → ∃ a : Fin d → z.G.CC, (∀ i, a i ≠ 0) ∧
      ∀ la μ : Fin d → z.G.CC, ∑ i, la i • yCAtEveryPrime z (w i) ∈ cuSAtEveryPrime z → ∑ i, μ i • yCAtEveryPrime z (w i) = 0 →
        ∑ i, a i * la i * μ i = 0

end

end AbsoluteGrothendieck.W83
