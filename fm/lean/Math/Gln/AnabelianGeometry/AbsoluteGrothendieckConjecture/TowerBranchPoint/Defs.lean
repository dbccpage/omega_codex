import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Ctx p} {A : Arith X}

abbrev gl (e : ArithSemidirectProduct₂ A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)
def lin {M : Mod X} (z : Pt M) (a : Fin (M.d + 1) → ℂ_[p]) : z.G.CC := ∑ j, z.G.θ j * z.G.io (a j)
abbrev fm {M : Mod X} (z : Pt M) (j : Fin (M.d + 1)) : X.F → ℂ_[p] := fun v => form (z.c j) (M.ab v)
def Ept {M : Mod X} (z : Pt M) (q : z.G.De → X.F) (j k : Fin (M.d + 1)) : z.G.CC :=
  z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q δ)) i k
abbrev on {M : Mod X} (z z1 : Pt M) : Pt M := ⟨z1.c, z1.c_wt, z1.c_ind, z.G⟩
def Trn (f : ArithSemidirectProduct₂ A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v v', SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹ →
    (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (gl f) * gl f • w v
def Good (T : Pre0 A) (f : ArithSemidirectProduct₂ A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (gl f s)) ∧
  ∀ (V V' : Subgroup X.F) (w1 w2 w1' w2' : X.F → ℂ_[p]) (g1 g2 g1' g2' : T.KK), IsOpen (V : Set X.F) →
    w1 ∈ WeightOneHomomorphisms A V → w2 ∈ WeightOneHomomorphisms A V → Trn f V V' w1 w1' → Trn f V V' w2 w2' → T.IsFormOfHomomorphism V w1 g1 → T.IsFormOfHomomorphism V w2 g2 →
    T.IsFormOfHomomorphism V' w1' g1' → T.IsFormOfHomomorphism V' w2' g2' → ψ (g1 / g2) = g1' / g2'
def Mx (T : Pre0 A) (V : Subgroup X.F) : Prop :=
  ∀ s ∈ V, ∀ ψ : T.KK →+* T.KK, Good T (SemidirectProduct.inl s) ψ → s ∈ T.D
def Lead (T : Pre0 A) (O : Place (Qb p) T.KK) (W : Subgroup X.F) (y : X.F) : Prop :=
  ∀ w ∈ WeightOneHomomorphisms A W, ∀ w' ∈ WeightOneHomomorphisms A W, ∀ g g' : T.KK, T.IsFormOfHomomorphism W w g → T.IsFormOfHomomorphism W w' g' → w y = 0 → w' y ≠ 0 →
    O.1.valuation g < O.1.valuation g'
def IsCuspidalPlaceAtAllLevels (T : Pre0 A) (O : Place (Qb p) T.KK) (I : Subgroup X.F) : Prop :=
  ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∀ y ∈ I ⊓ W, Lead T O W y
def CuspCocycleIsCoboundary {M : Mod X} (z : Pt M) (y : X.F) (α : Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
    form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j
def IsCuspGeneratorAtLevel (M : Mod X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) : Prop :=
  IsOpen (U : Set X.F) ∧ M.V ≤ U ∧ Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ y ∈ M.V ∧ M.ab y = 0
def Fix (T : Pre0 A) (O : Place (Qb p) T.KK) (e : T.E) : Prop := ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1
def Sect (T : Pre0 A) (O : Place (Qb p) T.KK) {M : Mod X} (z : Pt M) (a : Fin (M.d + 1) → ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ e : T.E, (e : ArithSemidirectProduct₂ A).left ∈ M.V ∧
    gl (e : ArithSemidirectProduct₂ A) = (u : padicAbsGaloisGroup p) ∧ Fix T O e ∧
    ∀ j, form (z.c j) (M.ab (e : ArithSemidirectProduct₂ A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j
def HasFormsOfLargerOrder (T : Pre0 A) (O : Place (Qb p) T.KK) {M : Mod X} (z : Pt M) : Prop :=
  (∃ j g, T.IsFormOfHomomorphism M.V (fm z j) g ∧ g ≠ 0) ∧ ∃ w ∈ WeightOneHomomorphisms A M.V, ∃ g0, T.IsFormOfHomomorphism M.V w g0 ∧
    ∀ j g, T.IsFormOfHomomorphism M.V (fm z j) g → O.1.valuation g < O.1.valuation g0
def TendsToPlace {K CC : Type} [Field K] [Algebra (Qb p) K] [NormedField CC] (𝒰 : Ultrafilter ℕ) (io : ℕ → K → CC)
    (O : Place (Qb p) K) : Prop := ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0)
inductive IsKernelChain (V : Subgroup X.F) : Subgroup X.F → Prop
  | refl : IsKernelChain V V
  | step (M : Mod X) (k : ℕ) (W : Subgroup X.F) : IsKernelChain V M.V → M.IsFull → M.IsModPowerKernel k W → IsKernelChain V W
def Sub {M M1 : Mod X} (z : Pt M) (z1 : Pt M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
    (φ : z.G.CC ≃+* z1.G.CC) : Prop :=
  M1.V ≤ M.V ∧ (∀ v ∈ M1.V, M.ab v = j (M1.ab v)) ∧ (∀ i a, form (z1.c (ι i)) a = form (z.c i) (j a)) ∧
  (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (z.G.io a) = z1.G.io a) ∧ ∀ i, φ (z.G.θ i) = z1.G.θ (ι i)
def Dat (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  z.Alg A ∧ OmZ T z g ∧ g ≠ 0 ∧ Gens T M.V B U ∧ z.Grp U ∧ ∀ j, g j ∈ B
def IsZeroWithClass₂ (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  ∑ j, z.G.θ j * io (g j) = 0 ∧ z.Cl x ∧ IsPt T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
  (∀ k, ∃ w ∈ z.K x, ∀ i, ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i) = z.G.hy (fun δ => M.ab (q δ)) i k) ∧
  ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
    ∃ e : T.E, (e : ArithSemidirectProduct₂ A).left ∈ M.V ∧ gl (e : ArithSemidirectProduct₂ A) = (u : padicAbsGaloisGroup p) ∧
      (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂ A).left)
def Scl {M : Mod X} (z : Pt M) (zn : ℕ → Pt M) (e : ℕ → Fin (M.d + 1) → ℕ) : Prop :=
  ∀ n j, (zn n).c j = (p : ℂ_[p]) ^ e n j • z.c j
def Shr {n : ℕ} (𝒰 : Ultrafilter ℕ) (J : Set (Fin n)) (e : ℕ → Fin n → ℕ) : Prop :=
  ∀ j, (j ∈ J → ∀ N, e N j = 0) ∧ (j ∉ J → Tendsto (fun N => e N j) 𝒰 atTop)
def IsConjugateTower₂ (T T' : Pre A) (g : X.F) (φ : T.KK ≃+* T'.KK) : Prop :=
  (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧ φ T.x = T'.x ∧
  (∀ e : ArithSemidirectProduct₂ A, SemidirectProduct.inl g * e * (SemidirectProduct.inl g)⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
  (∀ (e : T.E) (e' : T'.E), (e' : ArithSemidirectProduct₂ A) = SemidirectProduct.inl g * (e : ArithSemidirectProduct₂ A) * (SemidirectProduct.inl g)⁻¹ →
    ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
  ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
    (∀ v, (g * v * g⁻¹ ∈ V' ↔ v ∈ V) ∧ w' (g * v * g⁻¹) = w v) →
    IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHomomorphisms A V' ↔ w ∈ WeightOneHomomorphisms A V) ∧ ∀ γ, T'.IsFormOfHomomorphism V' w' (φ γ) ↔ T.IsFormOfHomomorphism V w γ
def Base (A : Arith X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : Mod X) (z : Pt M) : Prop :=
  IsCuspGeneratorAtLevel M c t y U ∧ z.Alg A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
  (∀ w ∈ WeightOneHomomorphisms A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
  (∃ α H, CuspCocycleIsCoboundary z y α H ∧ z.m (lin z α) = 1) ∧
  ∀ x, z.Cl x → z.eta x = 0 → ∃ f ∈ U, ∃ α H, CuspCocycleIsCoboundary z (f * y * f⁻¹) α H ∧ z.m (lin z α) = 1 ∧ Eqv z.β (lin z α) x
end
variable (p)

def ClassesOverCappedCusp : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → ∃ (y : X.F) (M : Mod X) (z : Pt M), Base A c t y U M z

def VisibleClassFromTower : Prop := ∀ (X : Ctx p) (A : Arith X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : Mod X) (z : Pt M), M.V ≤ N → M.IsFull → z.Level → z.Alg A →
      ∀ y, z.IsVisible₂ y → ∃ x, z.Cl x ∧ z.HasBlockPointAt x y ∧ ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 M.V ∧
        ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPt T.toPre0 M.V z.G io q ∧
          z.eta x = - z.G.hy fun δ => M.ab (q δ)

structure In : Prop where
  h : TowerFormsPoints.In p
  emb : L0.EmbeddingStatement p
  eig : EigenvectorStatement p
  bc : BaseChangeStatement p
  dual : ClassDuality p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  ce : ConstantClassPlane.ConstantClassDimensionBound p
  vis : W80.EveryPointVisible p
  r4 : W80.EigensectionValueClusterLimit p
  same : W80.CurveUniqueness p
  mult : W80.CoverMultiplicityFullLattice p
  pointProperty : W80.EigensectionValuesAtZero p
  step0 : W80.StepZeroStatement p
  dec : W77.WeightZeroOneDecomposition p
  cusp : W77.CuspCondition p
  pow : PadicPowers p
  cen : CentraliserProperties p
  span : TowerFormsPoints.AlgebraicFormsSpan p
  finL : TowerFormsPoints.FiniteSetInFiniteExtension p
  tw : TowerFormsPoints.TwistedConjugationAction p
  gens : GeneratorsOpenStabiliser p
  perf : PerfectnessStatement p
  lim : TowerFormsPoints.LimitProperties
  c3 : TowerFormsPoints.HyperplanePointGivesBlock p
  c3y : L1.HyperplaneClassEigensectionValues p
  c7p : L1.CuspClassesMultiplicityOne p
  ff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M],
    TowerFormsPoints.HyperplanePointsTendToPlace (Qb p) M ∧ TowerFormsPoints.OrbitCountBound (Qb p) M ∧ TowerFormsPoints.ConstantClassDimensionBound (Qb p) M

end
end AbsoluteGrothendieck.W82
