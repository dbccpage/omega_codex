import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement

namespace AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

abbrev PS (m : ℕ) (CC : Type) : Type := MvPowerSeries (Fin (m + 1)) CC
abbrev LeafSeriesFractionField (m : ℕ) (CC : Type) [Field CC] : Type := FractionRing (PS m CC)

section Series
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

def ex (y : Fin (m + 1) → CC) : PS m CC := fun I => ∏ i, y i ^ I i / ((I i).factorial : CC)
def HasGaussNormLe (r : Fin (m + 1) → ℝ) (g : PS m CC) (K : ℝ) : Prop :=
  MvPowerSeries.IsRestricted r g ∧ ∀ I : Fin (m + 1) →₀ ℕ, ‖MvPowerSeries.coeff I g‖ * ∏ i, r i ^ I i ≤ K
def HLe (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (f : PS m CC) (K : ℝ) : Prop :=
  ∃ (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
    f = ∑ a ∈ T, ex (fun i => β i (a i)) * g a ∧ ∀ a ∈ T, HasGaussNormLe r (g a) K
def HolomorphicFunctions (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) : Set (PS m CC) := {f | ∃ K, HLe β r f K}
def Gen (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) : Prop :=
  ∀ i, 0 < r i ∧ (∃ t : CC, ‖t‖ = r i) ∧ ∀ a, r i * ‖β i a‖ ≠ expConvergenceRadius p
def WeightedEulerOperator (w : Fin (m + 1) → ℤ) (f : PS m CC) : PS m CC :=
  fun I => ((∑ i, w i * (I i : ℤ) : ℤ) : CC) * MvPowerSeries.coeff I f
abbrev ik : PS m CC →+* LeafSeriesFractionField m CC := algebraMap (PS m CC) (LeafSeriesFractionField m CC)
def EulerDerivationFractionField (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) : LeafSeriesFractionField m CC :=
  let q := IsLocalization.sec (nonZeroDivisors (PS m CC)) x
  (ik (WeightedEulerOperator w q.1) * ik (q.2 : PS m CC) - ik q.1 * ik (WeightedEulerOperator w (q.2 : PS m CC))) / ik (q.2 : PS m CC) ^ 2
def sK (m : ℕ) (CC : Type) [Field CC] : LeafSeriesFractionField m CC := algebraMap (PS m CC) (LeafSeriesFractionField m CC) (MvPowerSeries.X 0)
def NLe (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ (a : ℕ) (g : PS m CC), x * sK m CC ^ a = ik g ∧ HLe β r g (K * r 0 ^ a)
def PLe (Γ : Finset CC) (μ : ℝ) (P : Polynomial CC) (B : ℝ) : Prop :=
  ∀ γ ∈ Γ, ∀ k, ‖(Polynomial.taylor γ P).coeff k‖ * μ ^ k ≤ B
def Near (β : (Fin h → ℤ_[p]) → CC) (μ : ℝ) (x x' : CC) : Prop := ∃ a, ‖x' - x - β a‖ ≤ μ
def tw (γ : CC →+* CC) (u : Fin (m + 1) → CC) (f : PS m CC) : PS m CC :=
  fun I => (∏ i, u i ^ I i) * γ (MvPowerSeries.coeff I f)
def onL (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) : PS m CC :=
  MvPowerSeries.subst (fun l : Fin h => (ex fun i => β i (Pi.single l 1)) - 1) (MvPowerSeries.map io f)
end Series

structure LeafModule₂ (p : ℕ) [Fact p.Prime] (CC : Type) (m h R f : ℕ) where
  β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC
  w : Fin (m + 1) → ℤ
  T : Matrix (Fin R) (Fin R) (PS m CC)
  d : Fin R → PS m CC
  ρ : Fin f → Fin R → PS m CC

namespace LeafModule₂
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

def dK : Fin R → LeafSeriesFractionField m CC := fun r => ik (L.d r)
def W0 : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC) := Submodule.span (LeafSeriesFractionField m CC) {L.dK}
def W1 : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC) :=
  Submodule.span (LeafSeriesFractionField m CC) {ψ | ∀ k, ∑ r, ψ r * ik (L.ρ k r) = 0}
def LeafThetaConnection (ψ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC := fun r => EulerDerivationFractionField L.w (ψ r) - ∑ l, ψ l * ik (L.T l r)
def na (ψ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC := (sK m CC)⁻¹ • L.LeafThetaConnection ψ
def pol (P : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC :=
  P.sum fun k c => (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • L.na^[k] ψ
def KernelPreservingRows (O : Set (PS m CC)) : Set (Fin R → LeafSeriesFractionField m CC) :=
  {ψ | ψ ∈ L.W1 ∧ ∀ z : Fin R → PS m CC, (∀ r, z r ∈ O) → ∑ r, z r * L.d r = 0 →
    ∃ g ∈ O, ∑ r, ψ r * ik (z r) = ik g}
def Bd (r : Fin (m + 1) → ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∀ i j, NLe L.β r (ψ i * L.dK j - ψ j * L.dK i) K
def Acts (r : Fin (m + 1) → ℝ) (Γ : Finset CC) (μ : ℝ) : Prop :=
  ∃ K0 : ℝ, ∀ (P : Polynomial CC) (B : ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) (K : ℝ), PLe Γ μ P B → ψ ∈ L.W1 → L.Bd r ψ K →
    L.Bd r (L.pol P ψ) (K0 * B * K)
def GrowthSpace (r : Fin (m + 1) → ℝ) (μ : ℝ) (γ : CC) : Set (Fin R → LeafSeriesFractionField m CC) :=
  {ψ | ψ ∈ L.W1 ∧ ∃ K : ℝ, ∀ k : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ k) ψ) (K * μ ^ k)}
def GrowthClassSpan (r : Fin (m + 1) → ℝ) (μ : ℝ) (γ : CC) : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC) :=
  Submodule.span (LeafSeriesFractionField m CC) (L.GrowthSpace r μ γ)
def Good (μ : ℝ) (r : Fin (m + 1) → ℝ) : Prop :=
  Gen L.β r ∧ 1 ≤ μ * r 0 ∧ (∀ (i : Fin m) a, ‖(L.w i.succ : CC) * L.β i.succ a‖ * r i.succ ≤ μ * r 0) ∧
    ∃ Γ, L.Acts r Γ μ
def mul (μ : ℝ) (γ : CC) : ℕ := Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan (Classical.epsilon (L.Good μ)) μ γ) - 1
def Reps (μ : ℝ) (XX : Finset CC) : Prop :=
  (∀ x ∈ XX, 0 < L.mul μ x) ∧ (∀ x ∈ XX, ∀ x' ∈ XX, Near (L.β 0) μ x x' → x = x') ∧
    ∀ x, 0 < L.mul μ x → ∃ x0 ∈ XX, Near (L.β 0) μ x0 x
def Loc {n : ℕ} (wt : Fin n → ℤ) : Prop :=
  ∃ v : Fin n → Fin R → LeafSeriesFractionField m CC, (∀ k, v k ∈ L.W1 ∧ L.LeafThetaConnection (v k) - (wt k : LeafSeriesFractionField m CC) • v k ∈ L.W0) ∧
    LinearIndependent (LeafSeriesFractionField m CC) (Fin.cons L.dK v : Fin (n + 1) → Fin R → LeafSeriesFractionField m CC) ∧
    ∀ ψ, ψ ∈ L.KernelPreservingRows Set.univ ↔ ∃ g : Fin n → PS m CC, ψ - ∑ k, (ik (g k) : LeafSeriesFractionField m CC) • v k ∈ L.W0

structure Iso where
  γ : CC ≃+* CC
  γ_norm : ∀ x, ‖γ x‖ = ‖x‖
  u : Fin (m + 1) → CC
  u_norm : ∀ i, ‖u i‖ = 1
  q : (Fin h → ℤ_[p]) ≃ (Fin h → ℤ_[p])
  hq : ∀ i a, L.β i (q a) = u i * γ (L.β i a)
  γK : LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC
  γK_eq : ∀ g, γK (ik g) = ik (tw (γ : CC →+* CC) u g)
  J : Matrix (Fin R) (Fin R) (PS m CC)
  J' : Matrix (Fin R) (Fin R) (PS m CC)
  inv : J * J' = 1
  hol : ∀ r : Fin (m + 1) → ℝ, (∀ i, 0 < r i) → ∀ i j, J i j ∈ HolomorphicFunctions L.β r ∧ J' i j ∈ HolomorphicFunctions L.β r
  a : Fin (m + 1) → CC
  map_d : ∀ r, ∑ l, γK (L.dK l) * ik (J' l r) = L.dK r
  map_W1 : ∀ ψ, (fun r => ∑ l, γK (ψ l) * ik (J' l r)) ∈ L.W1 ↔ ψ ∈ L.W1
  map_Th : ∀ ψ ∈ L.W1, L.LeafThetaConnection (fun r => ∑ l, γK (ψ l) * ik (J' l r)) -
    (fun r => ∑ l, γK (L.LeafThetaConnection ψ l) * ik (J' l r)) -
    (ik (∑ i, MvPowerSeries.C (a i) * MvPowerSeries.X i) : LeafSeriesFractionField m CC) •
      (fun r => ∑ l, γK (ψ l) * ik (J' l r)) ∈ L.W0

def Iso.map {L : LeafModule₂ p CC m h R f} (y : L.Iso) (x : CC) : CC := y.u 0 * y.γ x + y.a 0
end LeafModule₂

variable (p : ℕ) [Fact p.Prime]

def LogarithmicVectorField {h : ℕ} (N : Matrix (Fin h) (Fin h) ℂ_[p]) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  ∑ i, (1 + MvPowerSeries.X i) * (∑ j, MvPowerSeries.C (N i j) * logOneAddX₂ p j) * MvPowerSeries.pderiv (R := ℂ_[p]) i f
abbrev zA {h : ℕ} : padicIntMvPowerSeries p h →+* padicComplexPowerSeries p h := MvPowerSeries.map (GaussFieldAbelConverse.zc p)
def acZ {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (a : Fin h → ℤ_[p]) : Fin h → ℤ_[p] :=
  fun j => ∑ i, a i * openActionMatrixEntry p act σ i j
def WtF {h : ℕ} (act : OpenInertiaAction p h) (w : ℤ) (c : Fin h → ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ σ ∈ H, ∀ a,
    form c (acZ p act σ a) = chi p (σ : padicAbsGaloisGroup p) ^ w * (σ : padicAbsGaloisGroup p) • form c a
def Pin {h R : ℕ} (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (r : ℝ)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) : Prop :=
  (∀ v w, hasSenDerivativeAtRadius p act r act.G U v w → w = fun i => LogarithmicVectorField p N (v i) + T.mulVec v i) ∧
  ∀ v : Fin R → padicComplexPowerSeries p h, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → padicComplexPowerSeries p h),
      (∀ l, ∃ w, hasSenDerivativeAtRadius p act r act.G U (u l) w) ∧
      vectorGaussNorm r (fun i => v i - ∑ l, MvPowerSeries.C (a l) * u l i) < ε

structure Dat where
  h : ℕ
  R : ℕ
  f : ℕ
  n : ℕ
  rk : R = n + f + 1
  p3 : 3 ≤ p
  act : OpenInertiaAction p h
  lat : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1
  cont : ∀ a, Continuous fun σ : act.G => act σ a
  N : Matrix (Fin h) (Fin h) ℂ_[p]
  ht : ∃ (c : Fin h → Fin h → ℂ_[p]) (w : Fin h → ℤ), LinearIndependent ℂ_[p] c ∧ ∀ k, WtF p act (w k) (c k)
  sen : ∀ (w : ℤ) (c : Fin h → ℂ_[p]), WtF p act w c → N.mulVec c = (w : ℂ_[p]) • c
  U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)
  mod : IsContinuousMatrixCocycle p act U
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)
  T_hol : ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] h r
  T_bd : ∃ (n1 : ℕ) (c' : ℝ), ∀ k, n1 ≤ k → ∀ i j,
    polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) (T i j) ≤ (p : ℝ) ^ ((k : ℝ) + c')
  T_eq : ∀ σ ∈ act.G, cocycleOverPadicComplex p U σ * T.map (semilinearSeriesAction₂ p act σ) = (cocycleOverPadicComplex p U σ).map (LogarithmicVectorField p N) + T * cocycleOverPadicComplex p U σ
  δ : Fin R → Fin h → ℤ_[p]
  δ_span : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ r, c r • δ r
  d_act : ∀ σ ∈ act.G, ∀ x, dZ p δ (auxiliaryActionDatum p act U σ x) = openActionSubst p act σ (dZ p δ x)
  d_th : ∀ r, ∑ l, T l r * zA p (th p (δ l) - 1) = LogarithmicVectorField p N (zA p (th p (δ r) - 1))
  ρ : Fin f → Fin R → padicIntMvPowerSeries p h
  d_ρ : ∀ k, dZ p δ (ρ k) = 0
  ρ_act : ∀ σ ∈ act.G, ∀ k, ∃ c : padicIntMvPowerSeries p h, auxiliaryActionDatum p act U σ (ρ k) = c • ρ k
  ρ_th : ∀ k, ∃ a : Fin h → ℂ_[p], ∀ r, LogarithmicVectorField p N (zA p (ρ k r)) + T.mulVec (fun l => zA p (ρ k l)) r =
    (1 + ∑ j, MvPowerSeries.C (a j) * logOneAddX₂ p j) * zA p (ρ k r)
  ρ_uni : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → padicIntMvPowerSeries p h, ∀ l,
    ∑ i, u i * ρ l i = if l = k then th p (δ r) - 1 else 0

variable {p}
namespace Dat
variable (M : Dat p) {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

def lfF (τ : padicComplexPowerSeries p M.h → padicComplexPowerSeries p M.h) (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC)
    (w : Fin (m + 1) → ℤ) : LeafModule₂ p CC m M.h M.R M.f where
  β := β
  w := w
  T := M.T.map fun g => onL io β (τ g)
  d := fun r => onL io β (τ (zA p (th p (M.δ r) - 1)))
  ρ := fun k r => onL io β (τ (zA p (M.ρ k r)))
def lf (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ) :
    LeafModule₂ p CC m M.h M.R M.f := M.lfF id io β w
def Tan (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ) : Prop :=
  (∀ x, ‖io x‖ = ‖x‖) ∧ w 0 = 1 ∧ ∀ i, β i ≠ 0 ∧ (∀ a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) ∧
    ∀ l, ∑ j, io (M.N l j) * β i (Pi.single j 1) = (w i : CC) * β i (Pi.single l 1)
def L1 : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] (io : ℂ_[p] →+* CC)
    (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ), M.Tan io β w →
    ∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → ∃ wt : Fin M.n → ℤ, (M.lfF (shift p ζ) io β w).Loc wt
def L2 (b cnt : ℕ) : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] (io : ℂ_[p] →+* CC)
    (β : Fin 2 → (Fin M.h → ℤ_[p]) → CC), M.Tan io β ![1, -(b : ℤ)] →
    (∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) →
      ∃ wt : Fin M.n → ℤ, (M.lfF (shift p ζ) io β ![1, -(b : ℤ)]).Loc wt) ∧
    ∃ wt : Fin M.n → ℤ, (M.lf io β ![1, -(b : ℤ)]).Loc wt ∧ (Finset.univ.filter fun k => wt k = b).card = cnt

variable {g : ℕ} (G : GaussField₂ p g)
def bt (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p]) : Fin (m + 1) → (Fin M.h → ℤ_[p]) → G.CC :=
  Fin.cons (fun a => ∑ k, G.θ k * G.io (form (c k) a)) fun i a => G.io (form (b i) a)
def at' (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ) :
    LeafModule₂ p G.CC m M.h M.R M.f := M.lf G.io (M.bt G c b) (Fin.cons 1 w)
def ln (c : Fin g → Fin M.h → ℂ_[p]) : LeafModule₂ p G.CC 0 M.h M.R M.f := M.at' G c Fin.elim0 Fin.elim0
def IsPt (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ) : Prop :=
  c ≠ 0 ∧ (∀ k, WtF p M.act 1 (c k)) ∧ (∀ i, w i ≠ 0 ∧ WtF p M.act (w i) (b i)) ∧
    LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b)
end Dat

section
variable (p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def AugmentationJetsHodgeTate (ρ : H0 →* MulAut F) : Prop := ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∀ j : ℕ,
  Spd p ρ {f | Continuous f ∧ ∀ l : List F, (∀ v ∈ l, v ∈ N) → l.length = j → ∀ y, dif l (fun z => f (z * y)) = 0}
def nxt (ρ : H0 →* MulAut F) (V : Subgroup F) : Subgroup F :=
  Subgroup.closure {v | v ∈ V ∧ ∀ l : F → ℤ_[p], IsHom p V l →
    (∀ y : V, (∀ φ ∈ HomsOfWeight₂ p ρ V 1, φ y = 0) → l y = 0) → (p : ℤ_[p]) ∣ l v}
def tow (ρ : H0 →* MulAut F) (V : Subgroup F) (i : ℕ) : Subgroup F := (nxt p ρ)^[i] V
def TowerIntersection (ρ : H0 →* MulAut F) (V : Subgroup F) : Subgroup F := ⨅ i, tow p ρ V i
end

variable (p)
structure Ctx where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  hyp : GalHypS p H0 F ρ
  Ph : Type
  [jG : Group Ph]
  [thickCoverTopology : TopologicalSpace Ph]
  [jTG : IsTopologicalGroup Ph]
  [thickCoverCompact : CompactSpace Ph]
  [jH : T2Space Ph]
  [jD : TotallyDisconnectedSpace Ph]
  g : ℕ
  gen : Fin g × Fin 2 → Ph
  pr : Ph →* F
  ρt : H0 →* MulAut Ph
  e : Multiplicative ℤ_[p] →* Ph
  lift : IsSpecialLift p ρ Ph g gen pr ρt e
  s : ℤ → ℕ
  unif : SenWeightsSurfaceGroups.Unif p ρ s
  jet : AugmentationJetsHodgeTate p ρ

attribute [instance] Ctx.iG Ctx.iT Ctx.iTG Ctx.iC Ctx.iH Ctx.iD Ctx.jG Ctx.thickCoverTopology Ctx.jTG Ctx.thickCoverCompact Ctx.jH Ctx.jD
variable {p}

structure Mod (X : Ctx p) extends Dat p where
  V : Subgroup X.F
  V_open : IsOpen (V : Set X.F)
  ab : X.F → Fin h → ℤ_[p]
  pair : Pair p X.ρ V act ab
  full : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0
  b : Fin R → V.comap X.pr
  free : IsFreeProPBasis p (V.comap X.pr) R b
  D : X.Ph → Fin R → padicIntMvPowerSeries p h
  fox : IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b Fin.elim0 D U
  δ_eq : ∀ r, δ r = ab (X.pr (b r))
  q : Fin f → X.Ph
  cos : ∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr
  ρ_eq : ∀ k, ρ k = D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹)
  pin : ∀ k : ℕ, Pin p act N (torsionPointRadius p k) U T

end
end AbsoluteGrothendieck.T0
