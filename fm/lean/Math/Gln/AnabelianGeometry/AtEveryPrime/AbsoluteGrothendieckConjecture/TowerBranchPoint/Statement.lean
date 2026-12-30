import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PointClassEigensectionValuesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io →
    ∑ j, z.G.θ j * io (g j) = 0 → ∃ x q, IsZeroWithClass₂AtEveryPrime T.toPre0AtEveryPrime z g B U io x q

def PointFormValueAtZeroAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X),
    (∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q →
      ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK), (fun v => form c (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V →
        T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k) ∧
    ∀ (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), z.Alg A →
      OmZAtEveryPrime T.toPre0AtEveryPrime z g → IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q →
      (∑ j, z.G.θ j * io (g j) = 0 ↔ ∀ k, ∑ j, z.G.θ j * EptAtEveryPrime z q j k = 0) ∧
      (∑ j, z.G.θ j * io (g j) = 0 → g ≠ 0 → TwoAtEveryPrime T.toPre0AtEveryPrime M.V ∧
        ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 → ∑ l, z.G.θ l * io (Dx (g l)) ≠ 0 ∧
          ∀ j k, EptAtEveryPrime z q j k = - (io (g j) * io (g k)) / ∑ l, z.G.θ l * io (Dx (g l)))

def ThirdPartStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), z.Alg A → z'.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0) →
    (∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 ∧ (∃ j k, EptAtEveryPrime z q0 j k ≠ 0) ∧
      ∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (EptAtEveryPrime z q0 j k)))) ∨
    ((∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
      ∃ O : Place (Qb p) T.KK, TendsToPlace 𝒰 (fun N => io N) O ∧
        ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l))

def UltrafilterTowerDatumConstantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (T : ℕ → PreAtEveryPrime A) (𝒰 : Ultrafilter ℕ)
    (Q : ℕ → Prop), M.IsFull → (∀ᶠ N in (𝒰 : Filter ℕ), Q N ∧ TwoAtEveryPrime (T N).toPre0AtEveryPrime M.V) →
    ∃ N0, Q N0 ∧ ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (n : ℕ) (G : GaussField₂ p n) (τ : (T N).KK →+* G.CC) (q' : G.De → X.F),
      IsPtAtEveryPrime (T N).toPre0AtEveryPrime M.V G τ q' → ∃ (io : (T N0).KK →+* G.CC) (q : G.De → X.F), IsPtAtEveryPrime (T N0).toPre0AtEveryPrime M.V G io q ∧
        ∀ c : Fin M.h → ℂ_[p], (fun v => form c (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = G.frm c (fun i => G.hy (fun δ => M.ab (q' δ)) i k)

def LimitClassHasPlaceCocycleAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (zn : ℕ → PtAtEveryPrime M)
    (e : ℕ → Fin (M.d + 1) → ℕ) (J : Finset (Fin (M.d + 1))) (𝒰 : Ultrafilter ℕ) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : ℕ → (T.KK →+* z.G.CC)) (x : ℕ → z.G.CC)
    (q : ℕ → z.G.De → X.F) (κ : z.G.CC) (O : Place (Qb p) T.KK) (a : Fin (M.d + 1) → ℂ_[p]),
    DatAtEveryPrime T.toPre0AtEveryPrime z g B U → SclAtEveryPrime z zn e → Shr 𝒰 (J : Set (Fin (M.d + 1))) e → TendsToPlace 𝒰 (fun N => io N) O →
    Tendsto x 𝒰 (𝓝 κ) →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₂AtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T.KK) ^ e N j * g j) B U (io N) (x N) (q N)) →
    (κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j) → ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ f : T.E,
      (f : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧ FixAtEveryPrime T.toPre0AtEveryPrime O f ∧ ∀ j ∈ J,
        form (z.c j) (M.ab (f : ArithSemidirectProduct₂AtEveryPrime A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) ∧
    ∀ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex → (∀ u ∈ H, ∀ f : T.E, (f : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V →
      glAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) = (u : padicAbsGaloisGroup p) → FixAtEveryPrime T.toPre0AtEveryPrime O f → ∀ j ∈ J,
        form (z.c j) (M.ab (f : ArithSemidirectProduct₂AtEveryPrime A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) →
      κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j)

def WeightOneFormsAlgebraicAtCuspsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F), IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V,
    ∀ y ∈ V, y ∈ Cusp X.x → ∃ a : Qb p, w y = algebraMap (Qb p) ℂ_[p] a

def ChainOpenNormalCofinalAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F),
    (∀ W, IsOpen (V : Set X.F) → IsKernelChainAtEveryPrime V W → IsOpen (W : Set X.F) ∧ W ≤ V ∧ ∀ v ∈ V, ∀ w ∈ W, v * w * v⁻¹ ∈ W) ∧
    ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V = V → M.IsFull → z.Level → z.Alg A → ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W, IsKernelChainAtEveryPrime V W ∧ W ≤ N

open Classical in
def TotalMultiplicityOverClassAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (W : Subgroup X.F), z.Alg A →
    IsKernelChainAtEveryPrime M.V W → ∃ (M1 : ModAtEveryPrime X) (z1 : PtAtEveryPrime M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
      (φ : z.G.CC ≃+* z1.G.CC), M1.V = W ∧ z1.Alg A ∧ SubAtEveryPrime z z1 j ι φ ∧ ∀ κ XX, z1.Reps XX →
        ∑ x ∈ XX.filter (fun x => ∃ a, x = φ (κ + z.β a)), z1.m x = W.relIndex M.V * z.m κ

def VanishingCuspClassAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (c : Fin X.n) (t y : X.F)
    (U : Subgroup X.F), 2 ≤ X.n → z.Alg A → IsCuspGeneratorAtLevelAtEveryPrime M c t y U → (∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H) ∧ ∀ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H →
      (∀ α' H', CuspCocycleIsCoboundaryAtEveryPrime z y α' H' → α' = α) ∧ z.Cl (linAtEveryPrime z α) ∧ ∃ w ∈ z.K (linAtEveryPrime z α),
        ∀ l : X.F → ℤ_[p], IsHom p M.V l → ∑ r, W72.ev0 w r * z.G.zp (l (M.b r)) = z.G.zp (l y)

def CuspKillingLatticeExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → z.Alg A → (∀ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ M.V, M.ab y = 0) →
      ∃ (y : X.F) (Mf : ModAtEveryPrime X) (zf : PtAtEveryPrime Mf) (s : StepAtEveryPrime z zf), s.k = 0 ∧ zf.Alg A ∧ IsCuspGeneratorAtLevelAtEveryPrime Mf c t y M.V ∧
        ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A Mf.V, w y = 0 → ∀ v ∈ Mf.V, Mf.ab v = 0 → w v = 0

def DepthZeroStepCuspValuesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), 2 ≤ X.n → z.Alg A →
    ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = 0 ∧ M'.IsFull ∧ z'.Alg A ∧
      ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) α H, IsCuspGeneratorAtLevelAtEveryPrime M c t y U → CuspCocycleIsCoboundaryAtEveryPrime z y α H → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
          {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' (linAtEveryPrime z α) ∧ ∃ w' ∈ (s.pt N).K x', v = W72.ev0 w'},
          ∀ i, ‖∑ r, v r * z'.G.zp (M'.ab (M'.b r) i) - z'.G.zp (M'.ab y i)‖ ≤ ε

def TowerEnlargementToStabilizerAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), NoStableNoncuspidalClass p X.ρ X.x →
    IsOpen (V : Set X.F) → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime V → ∃ (T' : PreAtEveryPrime A) (φ : T'.KK ≃+* T.KK), T'.Tower ∧
      MxAtEveryPrime T'.toPre0AtEveryPrime ⊤ ∧ ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime V G io q →
        IsPtAtEveryPrime T'.toPre0AtEveryPrime V G (io.comp φ) q

def AuxiliaryStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK),
    IsOpen (V : Set X.F) → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime ⊤ → (∀ d, T.MapsPlaceTo₃ d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (zn : ℕ → PtAtEveryPrime M)
      (e : ℕ → Fin (M.d + 1) → ℕ) (𝒰 : Ultrafilter ℕ), IsKernelChainAtEveryPrime V M.V → M.V ≤ N → M.IsFull → SclAtEveryPrime z zn e →
      ∀ (T1 T2 : PreAtEveryPrime A) (f1 f2 : X.F) (φ1 : T.KK ≃+* T1.KK) (φ2 : T.KK ≃+* T2.KK) g1 B1 U1 g2 B2 U2
        (io1 : ℕ → (T1.KK →+* z.G.CC)) (io2 : ℕ → (T2.KK →+* z.G.CC)) (x1 x2 : ℕ → z.G.CC)
        (q1 q2 : ℕ → z.G.De → X.F), f1 ∈ V → f2 ∈ V → IsConjugateTower₂AtEveryPrime T T1 f1 φ1 → IsConjugateTower₂AtEveryPrime T T2 f2 φ2 →
        DatAtEveryPrime T1.toPre0AtEveryPrime z g1 B1 U1 → DatAtEveryPrime T2.toPre0AtEveryPrime z g2 B2 U2 →
        TendsToPlace 𝒰 (fun N a => io1 N (φ1 a)) O → TendsToPlace 𝒰 (fun N a => io2 N (φ2 a)) O →
        (∀ᶠ N in (𝒰 : Filter ℕ),
          IsZeroWithClass₂AtEveryPrime T1.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T1.KK) ^ e N j * g1 j) B1 U1 (io1 N) (x1 N) (q1 N) ∧
          IsZeroWithClass₂AtEveryPrime T2.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T2.KK) ^ e N j * g2 j) B2 U2 (io2 N) (x2 N) (q2 N) ∧
          Eqv (onAtEveryPrime z (zn N)).β (x1 N) (x2 N)) → f2 * f1⁻¹ ∈ M.V

def CuspidalPlaceFixedByCuspGroupAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → c ≠ c0 → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime ⊤ →
    IsCuspidalPlaceAtAllLevelsAtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹)) → ∀ i ∈ Cyc (t * X.x c * t⁻¹), T.MapsPlaceTo₃ i O O

def ClassHasFormOfTowerZeroAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → M.IsFull → z.Level → z.Alg A →
      ∀ x, z.Cl x → ∃ T : PreAtEveryPrime A, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime ⊤ ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F),
        IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧ ∀ j k, EptAtEveryPrime z q j k = - z.E x j k

def LevelStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M M' : ModAtEveryPrime X)
    (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), 2 ≤ X.n → BaseAtEveryPrime A c t y U M z → s.k = 0 → M'.IsFull →
    ∀ᶠ N in atTop, (s.pt N).Level

def PlaceOverCuspClassAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
      U ≤ N → BaseAtEveryPrime A c t y U M z →
      (∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M'), M'.V = M.V ∧ M'.IsFull ∧ z'.Level ∧ z'.Alg A) ∧
      ∃ (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK), ∃ f ∈ U, ∃ α H, ∃ b : M.B, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime ⊤ ∧
        CuspCocycleIsCoboundaryAtEveryPrime z (f * y * f⁻¹) α H ∧ z.m (linAtEveryPrime z α) = 1 ∧ SectAtEveryPrime T.toPre0AtEveryPrime O z (fun j => α j + form (z.c j) b) ∧
        HasFormsOfLargerOrderAtEveryPrime T.toPre0AtEveryPrime O z

def ExhaustionAtOneLevelAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X)
    (z : PtAtEveryPrime M) α H (b : M.B) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK), 2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    c ≠ c0 → IsCuspGeneratorAtLevelAtEveryPrime M c t y U → z.Alg A → CuspCocycleIsCoboundaryAtEveryPrime z y α H → z.m (linAtEveryPrime z α) = 1 → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime ⊤ →
    SectAtEveryPrime T.toPre0AtEveryPrime O z (fun j => α j + form (z.c j) b) → HasFormsOfLargerOrderAtEveryPrime T.toPre0AtEveryPrime O z → (∀ d, T.MapsPlaceTo₃ d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W, IsKernelChainAtEveryPrime M.V W → W ≤ N →
      ∃ g ∈ M.V, ∀ y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ W, LeadAtEveryPrime T.toPre0AtEveryPrime O W (g⁻¹ * y1 * g)

def TowerHasBranchPointOfVisibleClassAtEveryPrime : Prop := InAtEveryPrime p → VisibleClassFromTowerAtEveryPrime p → L1.TowerHasBranchPointAtEveryPrime p

end

end AbsoluteGrothendieck.W82
