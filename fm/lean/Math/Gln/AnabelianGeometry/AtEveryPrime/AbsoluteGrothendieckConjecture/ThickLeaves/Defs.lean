import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure DatAtEveryPrime where
  h : ℕ
  R : ℕ
  f : ℕ
  n : ℕ
  rk : R = n + f + 1
  p3 : 2 ≤ p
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

namespace DatAtEveryPrime
open AbsoluteGrothendieck.T0.Dat
variable (M : DatAtEveryPrime p) {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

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
variable {g : ℕ} (G : GaussField₂ p g)

def bt (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p]) : Fin (m + 1) → (Fin M.h → ℤ_[p]) → G.CC :=
  Fin.cons (fun a => ∑ k, G.θ k * G.io (form (c k) a)) fun i a => G.io (form (b i) a)

def IsPt (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ) : Prop :=
  c ≠ 0 ∧ (∀ k, WtF p M.act 1 (c k)) ∧ (∀ i, w i ≠ 0 ∧ WtF p M.act (w i) (b i)) ∧
    LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b)

end DatAtEveryPrime

end

end AbsoluteGrothendieck.T0
