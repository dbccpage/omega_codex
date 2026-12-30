import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Statements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

section Defs
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
open Classical in
def zb (a : Fin m → ℕ∞) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : Fin (m + 1) → (Fin h → ℤ_[p]) → CC :=
  Fin.cons (β 0) fun i => if a i = ⊤ then 0 else β i.succ
def lev (j : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : Fin (m + 1) → (Fin h → ℤ_[p]) → CC :=
  Fin.cons (fun a => (p : CC) ^ j * β 0 a) fun i => β i.succ
def PowerDivisibleExponents (j : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : Set (Fin h → ℤ_[p]) :=
  {a | ∃ a', β 0 a = (p : CC) ^ j * β 0 a'}
def DD (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (A' : Set (Fin h → ℤ_[p])) : Set (PS m CC) :=
  {f | ∀ r, Gen β r → f ∈ CharacterSumFunctions β A' r}
def rd (p : ℕ) (R : ℝ) (δ : Fin m → ℝ) (n : ℕ) (a : Fin m → ℕ∞) : Fin (m + 1) → ℝ :=
  Fin.cons ((p : ℝ) ^ n * R) fun i => δ i * ((p : ℝ) ^ (n - (a i).toNat) * R)
def AbS [CharZero CC] {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (Q : DiscCoordinates β) (a : Fin m → ℕ∞)
    (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ f g : PS m CC, f ∈ HolomorphicFunctions β r ∧ g ∈ HolomorphicFunctions β r ∧ sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ x * ik g = ik f ∧
    Q.nu r f ≤ K * Q.nu r g

structure LeafModuleData (Dg : Set (PS m CC)) (q : PS m CC) (Γ : Type) (τ : Γ → PS m CC → PS m CC) (k r : ℕ) where
  N : ℕ
  e : Matrix (Fin k) (Fin k) (PS m CC)
  A : Matrix (Fin k) (Fin k) (PS m CC)
  e_mem : ∀ i j, e i j ∈ Dg
  A_mem : ∀ i j, A i j ∈ Dg
  e_idem : e * e = q ^ N • e
  e_tr : e.trace = (r : PS m CC) * q ^ N
  J : Γ → Matrix (Fin k) (Fin k) (PS m CC)
  J' : Γ → Matrix (Fin k) (Fin k) (PS m CC)
  J_mem : ∀ σ i j, J σ i j ∈ Dg ∧ J' σ i j ∈ Dg
  J_e : ∀ σ, e * J σ * e.map (τ σ) = q ^ N • (J σ * e.map (τ σ))
  J_inv : ∀ σ, ∃ M : ℕ, J' σ * J σ * e.map (τ σ) = (q * τ σ q) ^ M • e.map (τ σ)

namespace LeafModuleData
variable {Dg : Set (PS m CC)} {q : PS m CC} {Γ : Type} {τ : Γ → PS m CC → PS m CC} {k r : ℕ} (W : LeafModuleData Dg q Γ τ k r)
def mK (a : Fin m → ℕ∞) (M : Matrix (Fin k) (Fin k) (PS m CC)) : Matrix (Fin k) (Fin k) (LeafSeriesFractionField m CC) :=
  M.map fun f => ik (sp a f) / ik (sp a q) ^ W.N
def na (w : Fin (m + 1) → ℤ) (a : Fin m → ℕ∞) (x : Fin k → LeafSeriesFractionField m CC) : Fin k → LeafSeriesFractionField m CC :=
  (fun i => (sK m CC)⁻¹ * EulerDerivationFractionField w (x i)) + (W.mK a W.A).mulVec x
def pol (w : Fin (m + 1) → ℤ) (a : Fin m → ℕ∞) (P : Polynomial CC) (x : Fin k → LeafSeriesFractionField m CC) : Fin k → LeafSeriesFractionField m CC :=
  P.sum fun j c => (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • (W.na w a)^[j] x
def In (a : Fin m → ℕ∞) (x : Fin k → LeafSeriesFractionField m CC) : Prop := (W.mK a W.e).mulVec x = x
def Conn (w : Fin (m + 1) → ℤ) (τK : Γ → LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC) (v : Γ → CC) : Prop :=
  (∀ x, W.In 0 x → W.In 0 (W.na w 0 x)) ∧ ∀ σ x, W.In 0 x →
    (W.mK 0 (W.J σ)).mulVec (fun i => τK σ (W.na w 0 x i)) =
      (ik (MvPowerSeries.C (v σ)) : LeafSeriesFractionField m CC) • W.na w 0 ((W.mK 0 (W.J σ)).mulVec fun i => τK σ (x i))
end LeafModuleData
end Defs

variable (p : ℕ) [Fact p.Prime]

structure LeafData₂ (m : ℕ) where
  M : Dat p
  g : ℕ
  G : GaussField₂ p g
  c : Fin g → Fin M.h → ℂ_[p]
  b : Fin m → Fin M.h → ℂ_[p]
  w : Fin m → ℤ
  tan : M.Tan G.io (M.bt G c b) (Fin.cons 1 w)
  li : LinearIndependent G.CC (M.bt G c b)
  j : ℕ
  B : LatticeWithFormBasis G m
  hw : B.w = w
  H0_le : B.H0 ≤ M.act.G
  Y : Gal G B.H0
  eqv : ∀ (σ : Y.Γ) i a, M.bt G c b i (acZ p M.act (Y.res σ) a) = Y.ch σ (B.wt i) * σ • M.bt G c b i a
  to_A : ∀ x, ∃ a ∈ PowerDivisibleExponents j (M.bt G c b), ∀ i, B.β i x = M.bt G c b i a
  of_A : ∀ a ∈ PowerDivisibleExponents j (M.bt G c b), ∃ x, ∀ i, B.β i x = M.bt G c b i a
  τK : Y.Γ → LeafSeriesFractionField m G.CC ≃+* LeafSeriesFractionField m G.CC
  fieldAction_embedding : ∀ σ f, τK σ (ik f) = ik (Y.act B.wt σ f)
  r0 : Fin M.R
  r0_ne : M.bt G c b 0 (M.δ r0) ≠ 0
  R : ℝ
  δ : Fin m → ℝ
  gen : GenericAtAllScales (M.bt G c b) (rd p R δ 0 0)
  big : ∀ a, R * ‖M.bt G c b 0 a‖ < expConvergenceRadius p → a ∈ PowerDivisibleExponents j (M.bt G c b)
  dom : ∀ i : Fin m, δ i * ‖M.bt G c b i.succ (M.δ r0)‖ < ‖M.bt G c b 0 (M.δ r0)‖
  δ_le : ∀ i, δ i ≤ 1
  Q0 : DiscCoordinates (M.bt G c b)
  Q1 : DiscCoordinates (lev j (M.bt G c b))
  ρ0_ge : ∀ i, (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Q0.ρ i (rd p R δ 0 0 i)
  ρ1_ge : ∀ i, (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Q1.ρ i (rd p R δ 0 0 i)
  Nx : ℕ
  ξ : Fin Nx → Fin M.h → ℤ_[p]
  reps : ∀ a, ∃! i, a - ξ i ∈ PowerDivisibleExponents j (M.bt G c b)

variable {p}
namespace LeafData₂
variable {m : ℕ} (Z : LeafData₂ p m)
abbrev β : Fin (m + 1) → (Fin Z.M.h → ℤ_[p]) → Z.G.CC := Z.M.bt Z.G Z.c Z.b
def q : PS m Z.G.CC := MvPowerSeries.X 0 * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1)
def v (σ : Z.Y.Γ) : Z.G.CC := Z.Y.ch σ (-1)
abbrev M0 : Type := LeafModuleData (DD Z.β Set.univ) Z.q Z.Y.Γ (Z.Y.act Z.B.wt) Z.M.R Z.M.n
abbrev M1 : Type := LeafModuleData (DD Z.β (PowerDivisibleExponents Z.j Z.β)) Z.q Z.Y.Γ (Z.Y.act Z.B.wt) (Z.M.R * Z.Nx) (Z.M.n * Z.Nx)
def L (a : Fin m → ℕ∞) : LeafModule₂ p Z.G.CC m Z.M.h Z.M.R Z.M.f := Z.M.lf Z.G.io (zb a Z.β) Z.B.wt
def IsLevelZeroQuotientModule₂ (W : Z.M0) : Prop := W.Conn Z.B.wt Z.τK Z.v ∧
  (∀ a ψ, (W.In a ψ ↔ ψ ∈ (Z.L a).W1 ∧ ψ Z.r0 = 0) ∧ (W.In a ψ → W.In a (W.na Z.B.wt a ψ) ∧
    W.na Z.B.wt a ψ - (Z.L a).na ψ ∈ (Z.L a).W0)) ∧
  ∃ la : ℝ, ∀ n i j, Z.Q0.nu (rd p Z.R Z.δ n 0) (W.A i j) ≤ la * Z.Q0.nu (rd p Z.R Z.δ n 0) Z.q ^ W.N
def sm (a : Fin m → ℕ∞) (x : Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC :=
  fun l => ∑ i, ik (br (zb a Z.β) (Z.ξ i)) * x (finProdFinEquiv (l, i))
def IsDirectImageModule (W : Z.M0) (W' : Z.M1) : Prop := W'.Conn Z.B.wt Z.τK Z.v ∧ ∀ a x,
  Z.sm a ((W'.mK a W'.e).mulVec x) = (W.mK a W.e).mulVec (Z.sm a x) ∧
  Z.sm a (W'.na Z.B.wt a x) = W.na Z.B.wt a (Z.sm a x)
def Small (μ0 : ℝ) : Prop := (p : ℝ) ^ (1 / 2 : ℝ) * ‖PowerSeries.coeff 1 (Z.Q1.l 0)‖⁻¹ ≤ μ0 ∧
  ∀ i : Fin m, Z.δ i * ((p : ℝ) ^ (1 / 2 : ℝ) * ‖PowerSeries.coeff 1 (Z.Q1.l i.succ)‖⁻¹) ≤ μ0
def HasBoundedDirectImageGrowth (W : Z.M1) : Prop := ∃ la : ℝ, 0 < la ∧ ∀ n, ∃ K : ℝ, ∀ (t : ℕ) j i,
  AbS Z.Q1 0 (rd p Z.R Z.δ n 0) ((W.na Z.B.wt 0)^[t] (fun l => W.mK 0 W.e l j) i) (K * la ^ t)
def Lat (W : Z.M1) : Prop := ∀ n, ∃ (b : Fin (Z.M.n * Z.Nx) → Fin (Z.M.R * Z.Nx) → LeafSeriesFractionField m Z.G.CC)
    (B : Matrix (Fin (Z.M.n * Z.Nx)) (Fin (Z.M.n * Z.Nx)) (PS m Z.G.CC)),
  LinearIndependent (LeafSeriesFractionField m Z.G.CC) b ∧ (∀ j, W.In ⊤ (b j) ∧ ∀ i, ∃ K, AbS Z.Q1 ⊤ (rd p Z.R Z.δ n ⊤) (b j i) K) ∧
  (∀ i j, B i j ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n ⊤) ∧ sp ⊤ (B i j) = B i j) ∧
  ∀ j, W.na Z.B.wt ⊤ (b j) = ∑ i, (ik (B i j) : LeafSeriesFractionField m Z.G.CC) • b i
def LeafAlmostInvariantLowLevel : Prop := ∀ H : Subgroup Z.Y.Γ, IsOpen (H : Set Z.Y.Γ) → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ e : ℕ,
  ∀ a : Fin m → ℕ, ∃ n1 : ℕ, (∀ i, a i ≤ n1) ∧ ∀ (t : ℕ) (κ : Z.G.CC) (x y : PS m Z.G.CC) (ν : PS m Z.G.CC → ℝ),
    ν = Z.Q1.nu (rd p Z.R Z.δ (n1 + t) (fin a)) → κ ≠ 0 → x ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) → y ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β) →
    y ≠ 0 → ν x ≤ ‖κ‖ * ν y →
    (∀ σ ∈ H, ν (Z.Y.act Z.B.wt σ x * y - x * Z.Y.act Z.B.wt σ y) ≤ ε * ‖κ‖ * ν y ^ 2) →
    ∃ x0 ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β), ∃ y0 ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β), y0 ≠ 0 ∧
      ν (x ^ p ^ e * sc p t y0 - MvPowerSeries.C (κ ^ p ^ e) * y ^ p ^ e * sc p t x0) ≤
        (p : ℝ)⁻¹ * (‖κ‖ * ν y) ^ p ^ e * ν (sc p t y0)
def Splits (W : Z.M1) (μ : ℝ) : Prop := ∃ (Γ : Finset Z.G.CC) (a0 : Fin m → ℕ) (n2 : ℕ), ∀ (n : ℕ) (a : Fin m → ℕ∞),
  FiniteEntriesLe n a → (∀ i, (a0 i : ℕ∞) ≤ a i) → n2 ≤ n → ∃ K0 : ℝ, ∀ (P : Polynomial Z.G.CC) (B : ℝ) x (K : ℝ),
    PLe Γ μ P B → W.In a x → (∀ i, AbS Z.Q1 a (rd p Z.R Z.δ n a) (x i) K) →
    ∀ i, AbS Z.Q1 a (rd p Z.R Z.δ n a) (W.pol Z.B.wt a P x i) (K0 * B * K)
def PolynomialActsOnSpecialisation (a : Fin m → ℕ∞) (n : ℕ) (Γ : Finset Z.G.CC) (μ : ℝ) : Prop :=
  ∃ K0 : ℝ, ∀ (P : Polynomial Z.G.CC) (B : ℝ) (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) (K : ℝ), PLe Γ μ P B →
    ψ ∈ (Z.L a).W1 → (∀ i, ∃ f g : PS m Z.G.CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ ψ i * ik g = ik f) →
    (Z.L a).Bd (rd p Z.R Z.δ n a) ψ K → (Z.L a).Bd (rd p Z.R Z.δ n a) ((Z.L a).pol P ψ) (K0 * B * K)
end LeafData₂
variable (p)

def LineLatticeStatement : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ)
    (L : LeafModule₂ p CC 0 M.h M.R M.f) (r : Fin 1 → ℝ), L = M.lf io β w → M.L1 → M.Tan io β w → Gen β r →
    ∃ (a : ℕ) (v : Fin M.n → Fin M.R → PS 0 CC) (B : Matrix (Fin M.n) (Fin M.n) (PS 0 CC))
      (x : Fin M.n → Fin M.R → LeafSeriesFractionField 0 CC), (∀ k i, v k i ∈ HolomorphicFunctions β r ∧ sK 0 CC ^ a * x k i = ik (v k i)) ∧
      (∀ k l, B k l ∈ HolomorphicFunctions β r) ∧ (∀ k, x k ∈ L.W1) ∧
      LinearIndependent (LeafSeriesFractionField 0 CC) (Fin.cons L.dK x : Fin (M.n + 1) → Fin M.R → LeafSeriesFractionField 0 CC) ∧
      (∀ k, L.na (x k) - ∑ l, (ik (B l k) : LeafSeriesFractionField 0 CC) • x l ∈ L.W0) ∧
      ∀ ψ : Fin M.R → PS 0 CC, (∀ i, ψ i ∈ HolomorphicFunctions β r) → (fun i => (ik (ψ i) : LeafSeriesFractionField 0 CC)) ∈ L.W1 →
        ∃ y : Fin M.n → PS 0 CC, (∀ k, y k ∈ HolomorphicFunctions β r) ∧
          (sK 0 CC ^ a • fun i => (ik (ψ i) : LeafSeriesFractionField 0 CC)) - ∑ k, (ik (y k) : LeafSeriesFractionField 0 CC) • x k ∈ L.W0

def ExtensionStatement : Prop := ∀ (M : Dat p) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ), M.IsPt c b w →
    ∃ (m2 : ℕ) (b2 : Fin m2 → Fin M.h → ℂ_[p]) (w2 : Fin m2 → ℤ),
      M.Tan G.io (M.bt G c (Fin.append b b2)) (Fin.cons 1 (Fin.append w w2)) ∧
      LinearIndependent G.CC (M.bt G c (Fin.append b b2)) ∧ ∀ j : ℕ, ∃ B : LatticeWithFormBasis G (m + m2),
        B.w = Fin.append w w2 ∧ B.H0 ≤ M.act.G ∧
        (∀ (Y : Gal G B.H0) (σ : Y.Γ) i a, M.bt G c (Fin.append b b2) i (acZ p M.act (Y.res σ) a) =
          Y.ch σ (B.wt i) * σ • M.bt G c (Fin.append b b2) i a) ∧
        (∀ x, ∃ a ∈ PowerDivisibleExponents j (M.bt G c (Fin.append b b2)), ∀ i, B.β i x = M.bt G c (Fin.append b b2) i a) ∧
        ∀ a ∈ PowerDivisibleExponents j (M.bt G c (Fin.append b b2)), ∃ x, ∀ i, B.β i x = M.bt G c (Fin.append b b2) i a

def ComparisonStatement : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (n : ℕ) (a : Fin m → ℕ∞), FiniteEntriesLe n a →
    (∀ f : Fin Z.Nx → PS m Z.G.CC, (∀ i, f i ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n a)) →
      ∑ i, br (zb a Z.β) (Z.ξ i) * f i = 0 → f = 0) ∧
    ∃ C : ℝ, ∀ f ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n a), sp a f = f → ∃ u : Fin Z.Nx → PS m Z.G.CC,
      f = ∑ i, br (zb a Z.β) (Z.ξ i) * u i ∧ ∀ i, u i ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n a) ∧ sp a (u i) = u i ∧
        Z.Q1.nu (rd p Z.R Z.δ n a) (u i) ≤ C * Z.Q0.nu (rd p Z.R Z.δ n a) f
def LevelZeroModuleExists₂ : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m), ∃ W : Z.M0, Z.IsLevelZeroQuotientModule₂ W
def DirectImageExists : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (W : Z.M0), Z.IsLevelZeroQuotientModule₂ W → ∃ W' : Z.M1, Z.IsDirectImageModule W W'
def DirectImageBound₂ : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (W : Z.M0) (W' : Z.M1), Z.IsLevelZeroQuotientModule₂ W → Z.IsDirectImageModule W W' → Z.HasBoundedDirectImageGrowth W'
def LatticeStatement : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (W : Z.M0) (W' : Z.M1), Z.M.L1 → Z.IsLevelZeroQuotientModule₂ W → Z.IsDirectImageModule W W' → Z.Lat W'
def LeafAlmostInvariantFromLowLevel : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m), Z.LeafAlmostInvariantLowLevel
def CoordinateChangeSplitting : Prop := ProductGroupConnectionSplitting p → ∀ (m : ℕ) (Z : LeafData₂ p m) (W' : Z.M1) (μ0 μ : ℝ), 0 < μ0 → μ0 < μ → Z.Small μ0 →
    W'.Conn Z.B.wt Z.τK Z.v → Z.HasBoundedDirectImageGrowth W' → Z.Lat W' → Z.LeafAlmostInvariantLowLevel → Z.Splits W' μ
def SpecialCaseStatement : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (W : Z.M0) (W' : Z.M1) (μ : ℝ), Z.IsLevelZeroQuotientModule₂ W → Z.IsDirectImageModule W W' →
    Z.Splits W' μ → ∃ (Γ : Finset Z.G.CC) (a0 : Fin m → ℕ) (n2 : ℕ), ∀ (n : ℕ) (a : Fin m → ℕ∞),
      FiniteEntriesLe n a → (∀ i, (a0 i : ℕ∞) ≤ a i) → n2 ≤ n → Z.PolynomialActsOnSpecialisation a n Γ μ
def AssemblyStatement : Prop := ProductCoordinatesExist p → GaloisTheoryStatement p → ExtensionStatement p →
    (∀ (m : ℕ) (Z : LeafData₂ p m) (μ0 μ : ℝ), Z.M.L1 → 0 < μ0 → μ0 < μ → Z.Small μ0 →
      ∃ (Γ : Finset Z.G.CC) (a0 : Fin m → ℕ) (n2 : ℕ), ∀ (n : ℕ) (a : Fin m → ℕ∞),
        FiniteEntriesLe n a → (∀ i, (a0 i : ℕ∞) ≤ a i) → n2 ≤ n → Z.PolynomialActsOnSpecialisation a n Γ μ) → ThickLeafTheorem p
def ThickLeafTheoremOfSplitting : Prop := ProductGroupConnectionSplitting p → ThickLeafTheorem p

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent
