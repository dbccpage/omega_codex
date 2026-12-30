import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.W83
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  w : TowerFormsPoints.In p
  emb : L0.EmbeddingStatement p
  base : L0.BaseStatement p
  ons : RestrictionToSigmaRingHom p
  jet : ThetaEigenvalueOnJets p
  dual : ClassDuality p
  sx : ConstantClassPlane.ConstantClassBaseExists p
  lft : ConstantClassPlane.Lft_Cut p
  e91 : CofinalFunctionField p
  genG : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], ClassGroupPTorsion.QuotientBoundByGenus p (Qb p) M
  clo : W80.ClosedFormWeightSeparation p
  vis : W80.EveryPointVisible p
  ptY : W80.EigensectionValuesAtZero p
  abelRelationAnyGenus₂ : AbelRelationAnyGenus p

def TowerGenusLe : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)], AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    T.Full → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g
def CurveOfGenusBound : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    2 ≤ X.n → T.Full → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 X.x X.g
def GenusBoundMainStatement : Prop := In p → TowerHasBranchPoint p → ExistsFullTower p → L1c p
def LocalTheoremOpenSubgroup : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → Ext p ρ1 ρ x → HasHodgeTateHomology ρ1 → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → 2 ≤ n → NoStableNoncuspidalProcyclic p ρ1 x →
    IsCurve1 p ρ1 x g
def LocalTheoremReduction : Prop := GenusZeroDataExist p → L1c p → LocalTheoremOpenSubgroup p

section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

def NearbyHyperplanePoints : Prop := ∀ (Ω : Type) [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (n : ℕ) (g : Fin n → M) (θ : Fin n → Ω) (J : Finset (Fin n)) (φ0 : M →ₐ[k] Ω) (η : ℕ → k)
    (s : ℕ → Fin n → k) (𝒰 : Ultrafilter ℕ), AlgebraicIndependent k θ → (∃ j ∈ J, g j ≠ 0) →
    ∑ j ∈ J, θ j * φ0 (g j) = 0 → (∑ j ∈ Jᶜ, θ j * φ0 (g j) = 0 → ∀ j ∈ Jᶜ, g j = 0) →
    (∀ N, η N ≠ 0 ∧ ∀ j, (j ∈ J → s N j = 1) ∧ (j ∉ J → s N j = η N)) →
    Tendsto (fun N => ‖algebraMap k Ω (η N)‖) 𝒰 (𝓝 0) →
    ∃ φ : ℕ → (M →ₐ[k] Ω), (∀ᶠ N in (𝒰 : Filter ℕ), φ N ∈ HyperplanePointSet k (fun j => s N j • g j) θ) ∧
      ∀ a : M, Tendsto (fun N => φ N a) 𝒰 (𝓝 (φ0 a))

def HyperplanePointsSpan : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (n : ℕ)
    (g : Fin n → M) (θ : Fin n → Ω), AlgebraicIndependent k θ → g ≠ 0 →
    Module.finrank Ω (Submodule.span Ω {v : Fin n → Ω | ∃ φ ∈ HyperplanePointSet k g θ, v = fun j => φ (g j)}) + 1 ≤
      Module.finrank k (Submodule.span k (Set.range g)) ∧
    ∀ v : Fin n → Ω, (∀ a : Fin n → k, ∑ j, a j • g j = 0 → ∑ j, algebraMap k Ω (a j) * v j = 0) →
      ∑ j, θ j * v j = 0 → v ∈ Submodule.span Ω {v : Fin n → Ω | ∃ φ ∈ HyperplanePointSet k g θ, v = fun j => φ (g j)}

def CliffordGenusBound : Prop := ∀ (m N : ℕ) (f : Fin m → M), LinearIndependent k f → 0 < m → 3 ≤ N →
    FunctionFieldAdelesRiemannRoch.sysDeg k f + N ≤ 2 * m → 2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + N ≤ FunctionFieldAdelesRiemannRoch.sysDeg k f
end

def DiagonalFormKernelOrthogonal : Prop := ∀ (K : Type) [Field K] (d n : ℕ) (Y : Fin d → Fin n → K) (a : Fin d → K)
    (C : Submodule K (Fin n → K)), (∀ i, a i ≠ 0) → C ≤ Submodule.span K (Set.range Y) →
    (∀ la μ : Fin d → K, ∑ i, la i • Y i ∈ C → ∑ i, μ i • Y i = 0 → ∑ i, a i * la i * μ i = 0) →
    d + Module.finrank K C ≤ 2 * Module.finrank K (Submodule.span K (Set.range Y))

variable {p}
def T3 (X : Ctx p) (V : Subgroup X.F) : Prop := ∃ (c : Fin 3 → Fin X.n) (t : Fin 3 → X.F),
    ∀ i j : Fin 3, c i = c j → (∃ v ∈ V, ∃ s ∈ Cyc (X.x (c i)), t j = v * t i * s) → i = j
def RepresentsCusps (X : Ctx p) (V : Subgroup X.F) {N : ℕ} (c : Fin N → Fin X.n) (t : Fin N → X.F) : Prop :=
  ∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s
def Fix {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F) : Set X.F := {m | ∀ a ∈ T.CoverFunctionField V, T.a m a = a}
def Big {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F) : Prop := ∀ a ∈ T.M ⊤, a ∈ T.CoverFunctionField V
def IsPointOnHyperplane {X : Ctx p} {A : Arith X} (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK)
    (io : T.KK →+* z.G.CC) : Prop := IsEmbeddingOverAlgClosure₃ T z.G io ∧ ∑ j, z.G.θ j * io (g j) = 0
open Classical in
def wAt {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC) : ℕ :=
  ∑ x ∈ XX.filter (fun x => z.HasBlockPointAt x y), z.m x
def yC {X : Ctx p} {M : Mod X} (z : Pt M) (w : Fin M.R → PowerSeries z.G.CC) (j : Fin (M.d + 1)) : z.G.CC :=
  z.G.frm (z.c j) (yB z w)
def cuS {X : Ctx p} {M : Mod X} (z : Pt M) : Submodule z.G.CC (Fin (M.d + 1) → z.G.CC) :=
  Submodule.span z.G.CC {v | ∃ y ∈ M.V, y ∈ Cusp X.x ∧ v = fun j => z.G.io (form (z.c j) (M.ab y))}
def HasSingleClassMultiplicityOne {X : Ctx p} {A : Arith X} (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK)
    (io : T.KK →+* z.G.CC) (x : z.G.CC) : Prop :=
  M.IsFull ∧ z.Level ∧ z.Alg A ∧ T3 X M.V ∧ Big T M.V ∧ Fix T M.V ⊆ M.V ∧ OmZ T z g ∧ g ≠ 0 ∧ IsPointOnHyperplane T z g io ∧ z.m x = 1 ∧
    ∀ x', z.Cl x' → z.HasBlockPointAt x' (fun j => io (g j)) → Eqv z.β x x'
def Dat {X : Ctx p} {A : Arith X} (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  M.IsFull ∧ z.Alg A ∧ OmZ T z g ∧ g ≠ 0 ∧ Gens T M.V B U ∧ z.Grp U
variable (p)

def T3_Cut : Prop := ∀ X : Ctx p, (2 ≤ X.n → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ T3 X N) ∧
    ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → T3 X V → N3 X V ∧ (∀ V' ≤ V, T3 X V') ∧
      ∀ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F), RepresentsCusps X V c t → 3 ≤ N
def Fix_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), 2 ≤ X.n → T.Full →
    IsOpen (V : Set X.F) → T3 X V → (V : Set X.F) ⊆ Fix T.toPre0 V ∧ (∃ N : Subgroup X.F, (N : Set X.F) = Fix T.toPre0 V) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → T.CoverFunctionField V ≤ T.CoverFunctionField V') ∧ Two T.toPre0 V ∧
      (∀ (Ω : Type) [Field Ω] (io io' : T.KK →+* Ω), Big T.toPre0 V → (∀ a ∈ T.CoverFunctionField V, io' a = io a) →
        ∃ m ∈ Fix T.toPre0 V, ∀ a, io' a = io (T.a m a)) ∧
      ∀ m ∈ Fix T.toPre0 V, (∀ g ∈ T.Frm V, T.a m g = g) ∧
        ∀ (c : Fin X.n) (t : X.F), ∃ v ∈ V, ∃ i ∈ Cyc (t * X.x c * t⁻¹), m = v * i
def TowerRiemannHurwitz : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (N : ℕ)
    (c : Fin N → Fin X.n) (t : Fin N → X.F), T.Full → IsOpen (V : Set X.F) → RepresentsCusps X V c t →
    2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) : ℤ) - 2 + N = V.index * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 2 + X.n)
def CuspClassesSpanDimAndRelations : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (g : Fin (M.d + 1) → T.KK)
    (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F), T.Full → M.IsFull → z.Alg A → OmZ T.toPre0 z g →
    RepresentsCusps X M.V c t → N ≤ Module.finrank z.G.CC (cuS z) + 1 ∧ ∀ v ∈ cuS z, ∀ a : Fin (M.d + 1) → Qb p,
      ∑ j, a j • g j = 0 → ∑ j, z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * v j = 0

def At_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F),
    z.Alg A → OmZ T.toPre0 z g → g ≠ 0 → IsClassOfPoint T.toPre0 z B U io x q →
    z.HasBlockPointAt x (fun j => io (g j)) ∧ (∃ j k, z.E x j k ≠ 0) ∧
    ∀ (io' : T.KK →+* z.G.CC) (x' : z.G.CC) (q' : z.G.De → X.F), IsClassOfPoint T.toPre0 z B U io' x' q' →
      (∀ j, io' (g j) = io (g j)) → io' T.x = io T.x → z.eta x' = z.eta x
def ExistsSingleClassLevel : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → T.Full → ∃ (M : Mod X) (z : Pt M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (x : z.G.CC),
      HasSingleClassMultiplicityOne T.toPre0 z g io x
def Dis_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M M' : Mod X) (k : ℕ) (z : Pt M')
    (g : Fin (M'.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io io' : T.KK →+* z.G.CC)
    (x x' : z.G.CC) (q q' : z.G.De → X.F), 2 ≤ X.n → T.Full → T3 X M.V → Big T.toPre0 M.V →
    Fix T.toPre0 M.V ⊆ M.V → M.IsModPowerKernel k M'.V →
    Dat T.toPre0 z g B U → IsPointOnHyperplane T.toPre0 z g io → IsPointOnHyperplane T.toPre0 z g io' → IsClassOfPoint T.toPre0 z B U io x q →
    IsClassOfPoint T.toPre0 z B U io' x' q' → Eqv z.β x x' → ∀ a ∈ T.M M'.V, io' a = io a
def First_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M M' : Mod X) (z : Pt M) (z' : Pt M')
    (s : Step z z') (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (x : z.G.CC) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) (g' : ℕ → Fin (M'.d + 1) → T.KK) (W : Subgroup X.F), 2 ≤ X.n → T.Full →
    HasSingleClassMultiplicityOne T.toPre0 z g io x → (∀ N, Dat T.toPre0 (s.pt N) (g' N) B U) → (W : Set X.F) = Fix T.toPre0 M'.V →
    ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ (io' : T.KK →+* z'.G.CC) (x' : z'.G.CC) (q' : z'.G.De → X.F),
      IsPointOnHyperplane T.toPre0 (s.pt N) (g' N) io' ∧ IsClassOfPoint T.toPre0 (s.pt N) B U io' x' q' ∧
      (∀ XX, (s.pt N).Reps XX → wAt (s.pt N) XX (fun j => io' (g' N j)) ≤ M'.V.relIndex W) ∧
      ∀ x'', (s.pt N).Cl x'' → (s.pt N).HasBlockPointAt x'' (fun j => io' (g' N j)) → (s.pt N).eta x'' = (s.pt N).eta x'
def Trf_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io io' : T.KK →+* z.G.CC) (x x' : z.G.CC) (q q' : z.G.De → X.F)
    (XX : Finset z.G.CC) (w : ℕ), NoStableNoncuspidalClass p X.ρ X.x → N3 X M.V → z.Level → Dat T.toPre0 z g B U →
    IsPointOnHyperplane T.toPre0 z g io → IsPointOnHyperplane T.toPre0 z g io' → IsClassOfPoint T.toPre0 z B U io x q → IsClassOfPoint T.toPre0 z B U io' x' q' →
    z.Reps XX → w ≠ 0 → (∀ i k, z.etaAt XX (fun j => io (g j)) i k = w * z.eta x i k) →
    ∀ i k, z.etaAt XX (fun j => io' (g j)) i k = w * z.eta x' i k
def Wt_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∃ k0 : ℕ,
    ∀ (M' : Mod X) (z' : Pt M') (s : Step z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      ∀ (XX : Finset z'.G.CC) (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC) (w : ℕ), (s.pt N).Reps XX →
        (s.pt N).Cl x' → (s.pt N).HasBlockPointAt x' y → w < M'.R →
        (∀ i k, (s.pt N).etaAt XX y i k = w * (s.pt N).eta x' i k) → wAt (s.pt N) XX y = w
def One_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → T.Full → ∃ (M : Mod X) (z : Pt M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK)
      (U : Subgroup (padicInertiaSubgroup p)), T3 X M.V ∧ Dat T.toPre0 z g B U ∧
      ∀ io x q, IsPointOnHyperplane T.toPre0 z g io → IsClassOfPoint T.toPre0 z B U io x q → z.m x = 1 ∧
        ∀ io' x' q', IsPointOnHyperplane T.toPre0 z g io' → IsClassOfPoint T.toPre0 z B U io' x' q' → Eqv z.β x x' →
          ∀ a ∈ T.M M.V, io' a = io a

def W1_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → ∃ E1 : Submodule z.G.CC (Fin M.R → z.G.CC),
    (∀ x, ∀ w ∈ z.K x, W72.ev0 w ∈ E1) ∧
    (∀ y ∈ M.V, y ∈ Cusp X.x → W72.ev0 (fun r => onZ z.G.io z.β (M.D y r)) ∈ E1) ∧
    (∀ y ∈ M.V, ∀ j, yC z (fun r => onZ z.G.io z.β (M.D y r)) j = z.G.io (form (z.c j) (M.ab y))) ∧
    ∀ v ∈ E1, (∀ j, z.G.frm (z.c j) (fun i => ∑ r, v r * z.G.zp (M.ab (M.b r) i)) = 0) → v = 0
def KernelOrthogonalToCuspSpan : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (d : ℕ) (x : Fin d → z.G.CC)
    (w : Fin d → Fin M.R → PowerSeries z.G.CC), M.IsFull → M.Perfect → (∀ i i', Eqv z.β (x i) (x i') → i = i') →
    (∀ i, z.m (x i) = 1 ∧ w i ∈ z.K (x i) ∧ w i ≠ 0) → ∃ a : Fin d → z.G.CC, (∀ i, a i ≠ 0) ∧
      ∀ la μ : Fin d → z.G.CC, ∑ i, la i • yC z (w i) ∈ cuS z → ∑ i, μ i • yC z (w i) = 0 →
        ∑ i, a i * la i * μ i = 0

def CommonCuspExponent : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A), 2 ≤ X.n → T.Full →
    ∃ (O : Fin X.n → Place (Qb p) T.KK) (ν : Fin X.n → X.F) (h : ℤ_[p]ˣ), ∀ c,
      (∀ g, T.MapsPlaceTo₃ g (O c) (O c) ↔ g ∈ Cyc (X.x c)) ∧ T.Gen ⊤ (O c) (ν c) ∧ IsPadicPower₃ p (X.x c) h (ν c)

end
end AbsoluteGrothendieck.W83
