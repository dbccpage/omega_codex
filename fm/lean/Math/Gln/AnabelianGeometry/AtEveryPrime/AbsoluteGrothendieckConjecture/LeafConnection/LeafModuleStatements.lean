import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure LeafData₂AtEveryPrime (m : ℕ) where
  M : DatAtEveryPrime p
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

namespace LeafData₂AtEveryPrime
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafData₂
variable {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

abbrev β : Fin (m + 1) → (Fin Z.M.h → ℤ_[p]) → Z.G.CC := Z.M.bt Z.G Z.c Z.b

def q : PS m Z.G.CC := MvPowerSeries.X 0 * (br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1)

def v (σ : Z.Y.Γ) : Z.G.CC := Z.Y.ch σ (-1)

abbrev M0 : Type := LeafModuleData (DD Z.β Set.univ) Z.q Z.Y.Γ (Z.Y.act Z.B.wt) Z.M.R Z.M.n

abbrev M1 : Type := LeafModuleData (DD Z.β (PowerDivisibleExponents Z.j Z.β)) Z.q Z.Y.Γ (Z.Y.act Z.B.wt) (Z.M.R * Z.Nx) (Z.M.n * Z.Nx)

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

end LeafData₂AtEveryPrime
variable (p)

def ComparisonStatementAtEveryPrime : Prop := ∀ (m : ℕ) (Z : LeafData₂AtEveryPrime p m) (n : ℕ) (a : Fin m → ℕ∞), FiniteEntriesLe n a →
    (∀ f : Fin Z.Nx → PS m Z.G.CC, (∀ i, f i ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n a)) →
      ∑ i, br (zb a Z.β) (Z.ξ i) * f i = 0 → f = 0) ∧
    ∃ C : ℝ, ∀ f ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n a), sp a f = f → ∃ u : Fin Z.Nx → PS m Z.G.CC,
      f = ∑ i, br (zb a Z.β) (Z.ξ i) * u i ∧ ∀ i, u i ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n a) ∧ sp a (u i) = u i ∧
        Z.Q1.nu (rd p Z.R Z.δ n a) (u i) ≤ C * Z.Q0.nu (rd p Z.R Z.δ n a) f

def LeafAlmostInvariantFromLowLevelAtEveryPrime : Prop := ∀ (m : ℕ) (Z : LeafData₂AtEveryPrime p m), Z.LeafAlmostInvariantLowLevel

def CoordinateChangeSplittingAtEveryPrime : Prop := ProductGroupConnectionSplitting p → ∀ (m : ℕ) (Z : LeafData₂AtEveryPrime p m) (W' : Z.M1) (μ0 μ : ℝ), 0 < μ0 → μ0 < μ → Z.Small μ0 →
    W'.Conn Z.B.wt Z.τK Z.v → Z.HasBoundedDirectImageGrowth W' → Z.Lat W' → Z.LeafAlmostInvariantLowLevel → Z.Splits W' μ

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent
