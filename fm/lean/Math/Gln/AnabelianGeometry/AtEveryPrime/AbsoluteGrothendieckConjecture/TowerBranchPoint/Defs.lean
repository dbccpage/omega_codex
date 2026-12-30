import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

def linAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : Fin (M.d + 1) → ℂ_[p]) : z.G.CC := ∑ j, z.G.θ j * z.G.io (a j)

abbrev fmAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (j : Fin (M.d + 1)) : X.F → ℂ_[p] := fun v => form (z.c j) (M.ab v)

def EptAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (q : z.G.De → X.F) (j k : Fin (M.d + 1)) : z.G.CC :=
  z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q δ)) i k

abbrev onAtEveryPrime {M : ModAtEveryPrime X} (z z1 : PtAtEveryPrime M) : PtAtEveryPrime M := ⟨z1.c, z1.c_wt, z1.c_ind, z.G⟩

def TrnAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v v', SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹ →
    (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (glAtEveryPrime f) * glAtEveryPrime f • w v

def GoodAtEveryPrime (T : Pre0AtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (glAtEveryPrime f s)) ∧
  ∀ (V V' : Subgroup X.F) (w1 w2 w1' w2' : X.F → ℂ_[p]) (g1 g2 g1' g2' : T.KK), IsOpen (V : Set X.F) →
    w1 ∈ WeightOneHomomorphismsAtEveryPrime A V → w2 ∈ WeightOneHomomorphismsAtEveryPrime A V → TrnAtEveryPrime f V V' w1 w1' → TrnAtEveryPrime f V V' w2 w2' → T.IsFormOfHomomorphism V w1 g1 → T.IsFormOfHomomorphism V w2 g2 →
    T.IsFormOfHomomorphism V' w1' g1' → T.IsFormOfHomomorphism V' w2' g2' → ψ (g1 / g2) = g1' / g2'

def MxAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop :=
  ∀ s ∈ V, ∀ ψ : T.KK →+* T.KK, GoodAtEveryPrime T (SemidirectProduct.inl s) ψ → s ∈ T.D

def LeadAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (W : Subgroup X.F) (y : X.F) : Prop :=
  ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A W, ∀ w' ∈ WeightOneHomomorphismsAtEveryPrime A W, ∀ g g' : T.KK, T.IsFormOfHomomorphism W w g → T.IsFormOfHomomorphism W w' g' → w y = 0 → w' y ≠ 0 →
    O.1.valuation g < O.1.valuation g'

def IsCuspidalPlaceAtAllLevelsAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (I : Subgroup X.F) : Prop :=
  ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∀ y ∈ I ⊓ W, LeadAtEveryPrime T O W y

def CuspCocycleIsCoboundaryAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (y : X.F) (α : Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
    form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j

def IsCuspGeneratorAtLevelAtEveryPrime (M : ModAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) : Prop :=
  IsOpen (U : Set X.F) ∧ M.V ≤ U ∧ Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ y ∈ M.V ∧ M.ab y = 0

def FixAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) : Prop := ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1

def SectAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : Fin (M.d + 1) → ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧
    glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧ FixAtEveryPrime T O e ∧
    ∀ j, form (z.c j) (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j

def HasFormsOfLargerOrderAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Prop :=
  (∃ j g, T.IsFormOfHomomorphism M.V (fmAtEveryPrime z j) g ∧ g ≠ 0) ∧ ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V, ∃ g0, T.IsFormOfHomomorphism M.V w g0 ∧
    ∀ j g, T.IsFormOfHomomorphism M.V (fmAtEveryPrime z j) g → O.1.valuation g < O.1.valuation g0

inductive IsKernelChainAtEveryPrime (V : Subgroup X.F) : Subgroup X.F → Prop
  | refl : IsKernelChainAtEveryPrime V V
  | step (M : ModAtEveryPrime X) (k : ℕ) (W : Subgroup X.F) : IsKernelChainAtEveryPrime V M.V → M.IsFull → M.IsModPowerKernel k W → IsKernelChainAtEveryPrime V W

def SubAtEveryPrime {M M1 : ModAtEveryPrime X} (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
    (φ : z.G.CC ≃+* z1.G.CC) : Prop :=
  M1.V ≤ M.V ∧ (∀ v ∈ M1.V, M.ab v = j (M1.ab v)) ∧ (∀ i a, form (z1.c (ι i)) a = form (z.c i) (j a)) ∧
  (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (z.G.io a) = z1.G.io a) ∧ ∀ i, φ (z.G.θ i) = z1.G.θ (ι i)

def DatAtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  z.Alg A ∧ OmZAtEveryPrime T z g ∧ g ≠ 0 ∧ GensAtEveryPrime T M.V B U ∧ z.Grp U ∧ ∀ j, g j ∈ B

def IsZeroWithClass₂AtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  ∑ j, z.G.θ j * io (g j) = 0 ∧ z.Cl x ∧ IsPtAtEveryPrime T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
  (∀ k, ∃ w ∈ z.K x, ∀ i, ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i) = z.G.hy (fun δ => M.ab (q δ)) i k) ∧
  ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
    ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧
      (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)

def SclAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (zn : ℕ → PtAtEveryPrime M) (e : ℕ → Fin (M.d + 1) → ℕ) : Prop :=
  ∀ n j, (zn n).c j = (p : ℂ_[p]) ^ e n j • z.c j

def IsConjugateTower₂AtEveryPrime (T T' : PreAtEveryPrime A) (g : X.F) (φ : T.KK ≃+* T'.KK) : Prop :=
  (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧ φ T.x = T'.x ∧
  (∀ e : ArithSemidirectProduct₂AtEveryPrime A, SemidirectProduct.inl g * e * (SemidirectProduct.inl g)⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
  (∀ (e : T.E) (e' : T'.E), (e' : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl g * (e : ArithSemidirectProduct₂AtEveryPrime A) * (SemidirectProduct.inl g)⁻¹ →
    ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
  ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
    (∀ v, (g * v * g⁻¹ ∈ V' ↔ v ∈ V) ∧ w' (g * v * g⁻¹) = w v) →
    IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHomomorphismsAtEveryPrime A V' ↔ w ∈ WeightOneHomomorphismsAtEveryPrime A V) ∧ ∀ γ, T'.IsFormOfHomomorphism V' w' (φ γ) ↔ T.IsFormOfHomomorphism V w γ

def BaseAtEveryPrime (A : ArithAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) : Prop :=
  IsCuspGeneratorAtLevelAtEveryPrime M c t y U ∧ z.Alg A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
  (∀ w ∈ WeightOneHomomorphismsAtEveryPrime A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
  (∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H ∧ z.m (linAtEveryPrime z α) = 1) ∧
  ∀ x, z.Cl x → z.eta x = 0 → ∃ f ∈ U, ∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z (f * y * f⁻¹) α H ∧ z.m (linAtEveryPrime z α) = 1 ∧ Eqv z.β (linAtEveryPrime z α) x

end
variable (p)

def ClassesOverCappedCuspAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → ∃ (y : X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), BaseAtEveryPrime A c t y U M z

def VisibleClassFromTowerAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → M.IsFull → z.Level → z.Alg A →
      ∀ y, z.IsVisible₂ y → ∃ x, z.Cl x ∧ z.HasBlockPointAt x y ∧ ∃ T : PreAtEveryPrime A, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime M.V ∧
        ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
          z.eta x = - z.G.hy fun δ => M.ab (q δ)

structure InAtEveryPrime : Prop where
  h : TowerFormsPoints.InAtEveryPrime p
  emb : L0.EmbeddingStatement p
  eig : EigenvectorStatementAtEveryPrime p
  bc : BaseChangeStatement p
  dual : ClassDualityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  ce : ConstantClassPlane.ConstantClassDimensionBoundAtEveryPrime p
  vis : W80.EveryPointVisibleAtEveryPrime p
  r4 : W80.EigensectionValueClusterLimitAtEveryPrime p
  same : W80.CurveUniquenessAtEveryPrime p
  mult : W80.CoverMultiplicityFullLatticeAtEveryPrime p
  pointProperty : W80.EigensectionValuesAtZeroAtEveryPrime p
  step0 : W80.StepZeroStatementAtEveryPrime p
  dec : W77.WeightZeroOneDecompositionAtEveryPrime p
  cusp : W77.CuspConditionAtEveryPrime p
  pow : PadicPowersAtEveryPrime p
  cen : CentraliserPropertiesAtEveryPrime p
  span : TowerFormsPoints.AlgebraicFormsSpanAtEveryPrime p
  finL : TowerFormsPoints.FiniteSetInFiniteExtension p
  tw : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p
  gens : GeneratorsOpenStabiliserAtEveryPrime p
  perf : PerfectnessStatementAtEveryPrime p
  lim : TowerFormsPoints.LimitProperties
  c3 : TowerFormsPoints.HyperplanePointGivesBlockAtEveryPrime p
  c3y : L1.HyperplaneClassEigensectionValuesAtEveryPrime p
  c7p : L1.CuspClassesMultiplicityOneAtEveryPrime p
  ff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M],
    TowerFormsPoints.HyperplanePointsTendToPlace (Qb p) M ∧ TowerFormsPoints.OrbitCountBound (Qb p) M ∧ TowerFormsPoints.ConstantClassDimensionBound (Qb p) M

end

end AbsoluteGrothendieck.W82
