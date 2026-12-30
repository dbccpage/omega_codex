import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PointClassEigensectionValues : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    z.Alg A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₃ T.toPre0 z.G io →
    ∑ j, z.G.θ j * io (g j) = 0 → ∃ x q, IsZeroWithClass₂ T.toPre0 z g B U io x q
def PointFormValueAtZero : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X),
    (∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPt T.toPre0 M.V G io q →
      ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK), (fun v => form c (M.ab v)) ∈ WeightOneHomomorphisms A M.V →
        T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k) ∧
    ∀ (z : Pt M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), z.Alg A →
      OmZ T.toPre0 z g → IsPt T.toPre0 M.V z.G io q →
      (∑ j, z.G.θ j * io (g j) = 0 ↔ ∀ k, ∑ j, z.G.θ j * Ept z q j k = 0) ∧
      (∑ j, z.G.θ j * io (g j) = 0 → g ≠ 0 → Two T.toPre0 M.V ∧
        ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 → ∑ l, z.G.θ l * io (Dx (g l)) ≠ 0 ∧
          ∀ j k, Ept z q j k = - (io (g j) * io (g k)) / ∑ l, z.G.θ l * io (Dx (g l)))
def ThirdPartStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M M' : Mod X) (z : Pt M) (z' : Pt M')
    (s : Step z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), z.Alg A → z'.Alg A → OmZ T.toPre0 z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPt T.toPre0 M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * Ept (on z' (s.pt N)) (q N) j k = 0) →
    (∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPt T.toPre0 M.V z.G io0 q0 ∧ (∃ j k, Ept z q0 j k ≠ 0) ∧
      ∀ j k, Tendsto (fun N => Ept (on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (Ept z q0 j k)))) ∨
    ((∀ j k, Tendsto (fun N => Ept (on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
      ∃ O : Place (Qb p) T.KK, TendsToPlace 𝒰 (fun N => io N) O ∧
        ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l))
def UltrafilterTowerDatumConstant : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (T : ℕ → Pre A) (𝒰 : Ultrafilter ℕ)
    (Q : ℕ → Prop), M.IsFull → (∀ᶠ N in (𝒰 : Filter ℕ), Q N ∧ Two (T N).toPre0 M.V) →
    ∃ N0, Q N0 ∧ ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (n : ℕ) (G : GaussField₂ p n) (τ : (T N).KK →+* G.CC) (q' : G.De → X.F),
      IsPt (T N).toPre0 M.V G τ q' → ∃ (io : (T N0).KK →+* G.CC) (q : G.De → X.F), IsPt (T N0).toPre0 M.V G io q ∧
        ∀ c : Fin M.h → ℂ_[p], (fun v => form c (M.ab v)) ∈ WeightOneHomomorphisms A M.V → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = G.frm c (fun i => G.hy (fun δ => M.ab (q' δ)) i k)
def ZerosTendToPlace : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F) (n : ℕ) (G : GaussField₂ p n)
    (g : Fin n → T.KK) (J : Set (Fin n)) (e : ℕ → Fin n → ℕ) (𝒰 : Ultrafilter ℕ) (O : Place (Qb p) T.KK),
    IsOpen (V : Set X.F) → (∀ j, g j ∈ T.M V) → Shr 𝒰 J e → (∃ j ∈ J, g j ≠ 0) →
    (∃ l, ∀ j ∈ J, O.1.valuation (g j) < O.1.valuation (g l)) →
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverAlgClosure₃ T.toPre0 G (io N)) ∧ TendsToPlace 𝒰 (fun N => io N) O ∧
      ∀ᶠ N in (𝒰 : Filter ℕ), ∑ j, G.θ j * io N ((p : T.KK) ^ e N j * g j) = 0
def LimitClassHasPlaceCocycle : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (zn : ℕ → Pt M)
    (e : ℕ → Fin (M.d + 1) → ℕ) (J : Finset (Fin (M.d + 1))) (𝒰 : Ultrafilter ℕ) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : ℕ → (T.KK →+* z.G.CC)) (x : ℕ → z.G.CC)
    (q : ℕ → z.G.De → X.F) (κ : z.G.CC) (O : Place (Qb p) T.KK) (a : Fin (M.d + 1) → ℂ_[p]),
    Dat T.toPre0 z g B U → Scl z zn e → Shr 𝒰 (J : Set (Fin (M.d + 1))) e → TendsToPlace 𝒰 (fun N => io N) O →
    Tendsto x 𝒰 (𝓝 κ) →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₂ T.toPre0 (on z (zn N)) (fun j => (p : T.KK) ^ e N j * g j) B U (io N) (x N) (q N)) →
    (κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j) → ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ f : T.E,
      (f : ArithSemidirectProduct₂ A).left ∈ M.V ∧ gl (f : ArithSemidirectProduct₂ A) = (u : padicAbsGaloisGroup p) ∧ Fix T.toPre0 O f ∧ ∀ j ∈ J,
        form (z.c j) (M.ab (f : ArithSemidirectProduct₂ A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) ∧
    ∀ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex → (∀ u ∈ H, ∀ f : T.E, (f : ArithSemidirectProduct₂ A).left ∈ M.V →
      gl (f : ArithSemidirectProduct₂ A) = (u : padicAbsGaloisGroup p) → Fix T.toPre0 O f → ∀ j ∈ J,
        form (z.c j) (M.ab (f : ArithSemidirectProduct₂ A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) →
      κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j)

def WeightOneFormsAlgebraicAtCusps : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F), IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHomomorphisms A V,
    ∀ y ∈ V, y ∈ Cusp X.x → ∃ a : Qb p, w y = algebraMap (Qb p) ℂ_[p] a
def ChainOpenNormalCofinal : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F),
    (∀ W, IsOpen (V : Set X.F) → IsKernelChain V W → IsOpen (W : Set X.F) ∧ W ≤ V ∧ ∀ v ∈ V, ∀ w ∈ W, v * w * v⁻¹ ∈ W) ∧
    ∀ (M : Mod X) (z : Pt M), M.V = V → M.IsFull → z.Level → z.Alg A → ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W, IsKernelChain V W ∧ W ≤ N
open Classical in
def TotalMultiplicityOverClass : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (W : Subgroup X.F), z.Alg A →
    IsKernelChain M.V W → ∃ (M1 : Mod X) (z1 : Pt M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
      (φ : z.G.CC ≃+* z1.G.CC), M1.V = W ∧ z1.Alg A ∧ Sub z z1 j ι φ ∧ ∀ κ XX, z1.Reps XX →
        ∑ x ∈ XX.filter (fun x => ∃ a, x = φ (κ + z.β a)), z1.m x = W.relIndex M.V * z.m κ
def VanishingCuspClass : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (c : Fin X.n) (t y : X.F)
    (U : Subgroup X.F), 2 ≤ X.n → z.Alg A → IsCuspGeneratorAtLevel M c t y U → (∃ α H, CuspCocycleIsCoboundary z y α H) ∧ ∀ α H, CuspCocycleIsCoboundary z y α H →
      (∀ α' H', CuspCocycleIsCoboundary z y α' H' → α' = α) ∧ z.Cl (lin z α) ∧ ∃ w ∈ z.K (lin z α),
        ∀ l : X.F → ℤ_[p], IsHom p M.V l → ∑ r, W72.ev0 w r * z.G.zp (l (M.b r)) = z.G.zp (l y)
def CuspKillingLatticeExists : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ (M : Mod X) (z : Pt M), M.V ≤ N → z.Alg A → (∀ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ M.V, M.ab y = 0) →
      ∃ (y : X.F) (Mf : Mod X) (zf : Pt Mf) (s : Step z zf), s.k = 0 ∧ zf.Alg A ∧ IsCuspGeneratorAtLevel Mf c t y M.V ∧
        ∀ w ∈ WeightOneHomomorphisms A Mf.V, w y = 0 → ∀ v ∈ Mf.V, Mf.ab v = 0 → w v = 0
def DepthZeroStepCuspValues : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), 2 ≤ X.n → z.Alg A →
    ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'), s.k = 0 ∧ M'.IsFull ∧ z'.Alg A ∧
      ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) α H, IsCuspGeneratorAtLevel M c t y U → CuspCocycleIsCoboundary z y α H → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
          {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' (lin z α) ∧ ∃ w' ∈ (s.pt N).K x', v = W72.ev0 w'},
          ∀ i, ‖∑ r, v r * z'.G.zp (M'.ab (M'.b r) i) - z'.G.zp (M'.ab y i)‖ ≤ ε

def TowerEnlargementToStabilizer : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), NoStableNoncuspidalClass p X.ρ X.x →
    IsOpen (V : Set X.F) → T.Tower → Mx T.toPre0 V → ∃ (T' : Pre A) (φ : T'.KK ≃+* T.KK), T'.Tower ∧
      Mx T'.toPre0 ⊤ ∧ ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPt T.toPre0 V G io q →
        IsPt T'.toPre0 V G (io.comp φ) q
def AuxiliaryStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F) (O : Place (Qb p) T.KK),
    IsOpen (V : Set X.F) → T.Tower → Mx T.toPre0 ⊤ → (∀ d, T.MapsPlaceTo₃ d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : Mod X) (z : Pt M) (zn : ℕ → Pt M)
      (e : ℕ → Fin (M.d + 1) → ℕ) (𝒰 : Ultrafilter ℕ), IsKernelChain V M.V → M.V ≤ N → M.IsFull → Scl z zn e →
      ∀ (T1 T2 : Pre A) (f1 f2 : X.F) (φ1 : T.KK ≃+* T1.KK) (φ2 : T.KK ≃+* T2.KK) g1 B1 U1 g2 B2 U2
        (io1 : ℕ → (T1.KK →+* z.G.CC)) (io2 : ℕ → (T2.KK →+* z.G.CC)) (x1 x2 : ℕ → z.G.CC)
        (q1 q2 : ℕ → z.G.De → X.F), f1 ∈ V → f2 ∈ V → IsConjugateTower₂ T T1 f1 φ1 → IsConjugateTower₂ T T2 f2 φ2 →
        Dat T1.toPre0 z g1 B1 U1 → Dat T2.toPre0 z g2 B2 U2 →
        TendsToPlace 𝒰 (fun N a => io1 N (φ1 a)) O → TendsToPlace 𝒰 (fun N a => io2 N (φ2 a)) O →
        (∀ᶠ N in (𝒰 : Filter ℕ),
          IsZeroWithClass₂ T1.toPre0 (on z (zn N)) (fun j => (p : T1.KK) ^ e N j * g1 j) B1 U1 (io1 N) (x1 N) (q1 N) ∧
          IsZeroWithClass₂ T2.toPre0 (on z (zn N)) (fun j => (p : T2.KK) ^ e N j * g2 j) B2 U2 (io2 N) (x2 N) (q2 N) ∧
          Eqv (on z (zn N)).β (x1 N) (x2 N)) → f2 * f1⁻¹ ∈ M.V
def CuspidalPlaceFixedByCuspGroup : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (T : Pre A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → c ≠ c0 → T.Tower → Mx T.toPre0 ⊤ →
    IsCuspidalPlaceAtAllLevels T.toPre0 O (Cyc (t * X.x c * t⁻¹)) → ∀ i ∈ Cyc (t * X.x c * t⁻¹), T.MapsPlaceTo₃ i O O
def ClassHasFormOfTowerZero : Prop := ∀ (X : Ctx p) (A : Arith X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : Mod X) (z : Pt M), M.V ≤ N → M.IsFull → z.Level → z.Alg A →
      ∀ x, z.Cl x → ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 ⊤ ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F),
        IsPt T.toPre0 M.V z.G io q ∧ ∀ j k, Ept z q j k = - z.E x j k
def LevelStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M M' : Mod X)
    (z : Pt M) (z' : Pt M') (s : Step z z'), 2 ≤ X.n → Base A c t y U M z → s.k = 0 → M'.IsFull →
    ∀ᶠ N in atTop, (s.pt N).Level
def PlaceOverCuspClass : Prop := ∀ (X : Ctx p) (A : Arith X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : Mod X) (z : Pt M),
      U ≤ N → Base A c t y U M z →
      (∃ (M' : Mod X) (z' : Pt M'), M'.V = M.V ∧ M'.IsFull ∧ z'.Level ∧ z'.Alg A) ∧
      ∃ (T : Pre A) (O : Place (Qb p) T.KK), ∃ f ∈ U, ∃ α H, ∃ b : M.B, T.Tower ∧ Mx T.toPre0 ⊤ ∧
        CuspCocycleIsCoboundary z (f * y * f⁻¹) α H ∧ z.m (lin z α) = 1 ∧ Sect T.toPre0 O z (fun j => α j + form (z.c j) b) ∧
        HasFormsOfLargerOrder T.toPre0 O z
def ExhaustionAtOneLevel : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : Mod X)
    (z : Pt M) α H (b : M.B) (T : Pre A) (O : Place (Qb p) T.KK), 2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    c ≠ c0 → IsCuspGeneratorAtLevel M c t y U → z.Alg A → CuspCocycleIsCoboundary z y α H → z.m (lin z α) = 1 → T.Tower → Mx T.toPre0 ⊤ →
    Sect T.toPre0 O z (fun j => α j + form (z.c j) b) → HasFormsOfLargerOrder T.toPre0 O z → (∀ d, T.MapsPlaceTo₃ d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W, IsKernelChain M.V W → W ≤ N →
      ∃ g ∈ M.V, ∀ y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ W, Lead T.toPre0 O W (g⁻¹ * y1 * g)

def TowerHasBranchPointOfVisibleClass : Prop := In p → VisibleClassFromTower p → L1.TowerHasBranchPoint p

end
end AbsoluteGrothendieck.W82
