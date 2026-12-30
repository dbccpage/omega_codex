import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val EigBasis Split ThetaConnection IsEig shift chi form dZ GaussField₂ onS es toV Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Dat LeafModule₂ LogarithmicVectorField zA WtF HolomorphicFunctions HLe NLe PLe Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure IsCuspSplittingData {h R f : ℕ} (n : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))
    (δ : Fin R → Fin h → ℤ_[p]) (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) (lam : Fin h → ℂ_[p]) : Prop where
  rk : R = n + f + 1
  p3 : 3 ≤ p
  lat : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1
  cont : ∀ a, Continuous fun σ : act.G => act σ a
  ht : ∃ (c : Fin h → Fin h → ℂ_[p]) (w : Fin h → ℤ), LinearIndependent ℂ_[p] c ∧ ∀ k, WtF p act (w k) (c k)
  sen : ∀ (w : ℤ) (c : Fin h → ℂ_[p]), WtF p act w c → N.mulVec c = (w : ℂ_[p]) • c
  mod : IsContinuousMatrixCocycle p act U
  T_hol : ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] h r
  T_bd : ∃ (n1 : ℕ) (c' : ℝ), ∀ k, n1 ≤ k → ∀ i j,
    polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) (T i j) ≤ (p : ℝ) ^ ((k : ℝ) + c')
  T_eq : ∀ σ ∈ act.G, cocycleOverPadicComplex p U σ * T.map (semilinearSeriesAction₂ p act σ) = (cocycleOverPadicComplex p U σ).map (LogarithmicVectorField p N) + T * cocycleOverPadicComplex p U σ
  δ_span : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ r, c r • δ r
  d_act : ∀ σ ∈ act.G, ∀ x, dZ p δ (auxiliaryActionDatum p act U σ x) = openActionSubst p act σ (dZ p δ x)
  d_th : ∀ r, ∑ l, T l r * zA p (th p (δ l) - 1) = LogarithmicVectorField p N (zA p (th p (δ r) - 1))
  d_ρ : ∀ k, dZ p δ (ρ k) = 0
  ρ_act : ∀ σ ∈ act.G, ∀ k, ∃ c : padicIntMvPowerSeries p h, auxiliaryActionDatum p act U σ (ρ k) = c • ρ k
  ρ_th : ∀ k, ∃ a : Fin h → ℂ_[p], ∀ r, LogarithmicVectorField p N (zA p (ρ k r)) + T.mulVec (fun l => zA p (ρ k l)) r =
    (1 + ∑ j, MvPowerSeries.C (a j) * logOneAddX₂ p j) * zA p (ρ k r)
  ρ_uni : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → padicIntMvPowerSeries p h, ∀ l,
    ∑ i, u i * ρ l i = if l = k then th p (δ r) - 1 else 0
  N2 : N * N = N
  lam_N : Matrix.vecMul lam N = 0
  lam_fix : ∀ σ ∈ act.G, semilinearSeriesAction₂ p act σ (OpenSubgroupModule.lg p lam) = OpenSubgroupModule.lg p lam
  jd : ∀ ζ : Fin h → ℂ_[p], IsPrimePowerTorsionPoint p ζ → ∃ y : Fin R → padicComplexPowerSeries p h, ∀ k : ℕ,
    ∃ (q : ℕ) (v : Fin q → Fin R → padicComplexPowerSeries p h) (w : Fin q → ℕ), (k = 0 → ∀ l, w l ≤ 1) ∧
      (∀ v' : Fin R → padicComplexPowerSeries p h, ∃ b : Fin q → ℂ_[p],
        VanishesToOrderModuloSpan p (Set.range ρ) ζ k (v' - ∑ l, (MvPowerSeries.C (b l) : padicComplexPowerSeries p h) • v l)) ∧
      ∀ l, VanishesToOrderModuloSpan p (Set.range ρ) ζ k (OpenSubgroupModule.SenOperatorOnVectors p N (T.map (shift p ζ)) (v l) + OpenSubgroupModule.lg p lam • v l -
        dz p δ ζ (v l) • y - (w l : padicComplexPowerSeries p h) • v l)

section
variable {p} {h R f n : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]}
def IsCuspSplittingData.dat (H : IsCuspSplittingData p n act N U T δ ρ lam) : Dat p :=
  { h := h, R := R, f := f, n := n, rk := H.rk, p3 := H.p3, act := act, lat := H.lat, cont := H.cont, N := N,
    ht := H.ht, sen := H.sen, U := U, mod := H.mod, T := T, T_hol := H.T_hol, T_bd := H.T_bd, T_eq := H.T_eq,
    δ := δ, δ_span := H.δ_span, d_act := H.d_act, d_th := H.d_th, ρ := ρ, d_ρ := H.d_ρ, ρ_act := H.ρ_act,
    ρ_th := H.ρ_th, ρ_uni := H.ρ_uni }
end

def leafModule (M : Dat p) (lam ζ : Fin M.h → ℂ_[p]) {CC : Type} [NontriviallyNormedField CC] {m : ℕ}
    (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) : LeafModule₂ p CC m M.h M.R M.f :=
  { M.lfF (shift p ζ) io β (Fin.cons 1 0) with
    T := (M.lfF (shift p ζ) io β (Fin.cons 1 0)).T + Matrix.diagonal fun _ => onL io β (OpenSubgroupModule.lg p lam) }

section Line
variable {p} {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R f : ℕ}
def IsNonzeroWeightOneForm (io : ℂ_[p] →+* CC) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (β : (Fin h → ℤ_[p]) → CC) : Prop :=
  (∀ a, ‖io a‖ = ‖a‖) ∧ W72.Lin io β ∧ β ≠ 0 ∧ ∀ l, ∑ j, io (N l j) * β (Pi.single j 1) = β (Pi.single l 1)
def dL (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (δ : Fin R → Fin h → ℤ_[p]) (r : Fin R) :
    PowerSeries CC := res p io β ζ (iA p (th p (δ r))) - 1
def cuspVectorOnLine (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (ρ : Fin f → Fin R → padicIntMvPowerSeries p h)
    (k : Fin f) (r : Fin R) : PowerSeries CC := res p io β ζ (iA p (ρ k r))
def cL (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) :
    Submodule (PowerSeries CC) (Fin R → PowerSeries CC) :=
  Submodule.span (PowerSeries CC) (Set.range (cuspVectorOnLine io β ζ ρ))
structure IsGradedKernelProjector (F : Subfield CC) (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (d : Fin R → PowerSeries CC) (w : Fin f → Fin R → PowerSeries CC)
    (T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)) : Prop where
  inF : ∀ i j n, PowerSeries.coeff n (T' i j) ∈ F
  sat : ∀ v ∈ Sat (Submodule.span (PowerSeries CC) (Set.range w)), T' *ᵥ v = T *ᵥ v ∧ e *ᵥ v = 0
  ker : ∀ v, d ⬝ᵥ v = 0 → T' *ᵥ v - T *ᵥ v ∈ Submodule.span (PowerSeries CC) (Set.range w) ∧
    v - e *ᵥ v ∈ Sat (Submodule.span (PowerSeries CC) (Set.range w))
  quo : ∀ v, d ⬝ᵥ (T' *ᵥ v) = d ⬝ᵥ (T *ᵥ v) ∧ d ⬝ᵥ (e *ᵥ v) = 0
  val : ∀ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ →
    T'.map (val β ψ) = (3 : CC) • T.map (val β ψ) ^ 2 - (2 : CC) • T.map (val β ψ) ^ 3
  hol : ∀ i j, Hol β (T' i j) ∧ Hol β (e i j)
  idem : e * e = e
  comm : ∀ v, e *ᵥ ThetaConnection T' v = ThetaConnection T' (e *ᵥ v)
  bq : ∃ C : Matrix (Fin R) (Fin R) (PowerSeries CC), (∀ i j, Hol β (C i j)) ∧
    (1 - T') * T' = (PowerSeries.X : PowerSeries CC) • C
  rest : ∃ (x : Fin f → CC) (w0 : Fin R → PowerSeries CC), (∀ k, IsEig β T' (x k) (w k)) ∧ IsEig β T' 0 w0 ∧
    d ⬝ᵥ w0 = PowerSeries.X ∧ e *ᵥ w0 = 0 ∧ ∀ j : Fin R,
      (∃ (a : Fin f → PowerSeries CC) (b : PowerSeries CC), (∀ k, Hol β (a k)) ∧ Hol β b ∧
        (fun i => ((1 - e) * T') i j) = ∑ k, a k • w k + b • w0) ∧
      ∃ (a : Fin f → PowerSeries CC) (b : PowerSeries CC), (∀ k, Hol β (a k)) ∧ Hol β b ∧
        (fun i => PowerSeries.X * (1 - e) i j) = ∑ k, a k • w k + b • w0
end Line

def Mark_Cut : Prop := ∀ (X : Up.L0.Ctx p) (M : Up.L0.Mod X),
    ∃ (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V), MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y

def Dat_Cut : Prop := ∀ (X : Up.L0.Ctx p) (M : Up.L0.Mod X) (act : OpenInertiaAction p M.h)
    (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)), Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U →
    IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Up.L0.Rad X.x : Set X.F)) M.lam →
    ∀ (g f : ℕ) (α β : Fin g → M.V) (y : Fin f → M.V), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    ∃ (n : ℕ) (act' : OpenInertiaAction p M.h) (N : Matrix (Fin M.h) (Fin M.h) ℂ_[p]), act'.G ≤ act.G ∧
      (∀ σ ∈ act'.G, act' σ = act σ) ∧
      (∀ t u, isLogHodgeTateDecomposition p M.d M.e c up t u → ∀ F, LogarithmicVectorField p N F = senDerivation₂ p M.d M.e c t F) ∧
      IsCuspSplittingData p n act' N U M.T (fun r => M.ab (M.b r)) (fun k => M.D (y k)) M.lam ∧
      Submodule.span (padicIntMvPowerSeries p M.h) (M.D '' (Up.L0.Rad X.x : Set X.F)) =
        Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun k => M.D (y k)) ∧
      (∀ j, WtF p act' 1 fun i => c j (Pi.single i 1)) ∧ ∀ l, WtF p act' 0 fun i => up l (Pi.single i 1)

def Gen_Cut : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingData p n act N U T δ ρ lam →
    ∀ ζ : Fin h → ℂ_[p], IsPrimePowerTorsionPoint p ζ → ∃ y : Fin R → padicComplexPowerSeries p h, ∀ k : ℕ,
    ∃ (q : ℕ) (v : Fin q → Fin R → padicComplexPowerSeries p h) (w : Fin q → ℕ), (∀ l, w l ≤ 1) ∧
      (∀ v' : Fin R → padicComplexPowerSeries p h, ∃ b : Fin q → padicComplexPowerSeries p h, VanishesToOrderModuloSpan p (Set.range ρ) ζ k (v' - ∑ l, b l • v l)) ∧
      ∀ l, VanishesToOrderModuloSpan p (Set.range ρ) ζ k (OpenSubgroupModule.SenOperatorOnVectors p N (T.map (shift p ζ)) (v l) + OpenSubgroupModule.lg p lam • v l -
        dz p δ ζ (v l) • y - (w l : padicComplexPowerSeries p h) • v l)

def L1_Cut : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam (H : IsCuspSplittingData p n act N U T δ ρ lam), H.dat.L1

def Stab_Cut : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingData p n act N U T δ ρ lam →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC)
      (ζ : Fin h → ℂ_[p]), IsNonzeroWeightOneForm io N β → IsPrimePowerTorsionPoint p ζ → ∀ v0 v1 v2 v3 : Fin R → PowerSeries CC,
      dL io β ζ δ ⬝ᵥ v0 = 0 → v1 = ThetaConnection (T.map (res p io β ζ)) v0 → v2 = ThetaConnection (T.map (res p io β ζ)) v1 →
      v3 = ThetaConnection (T.map (res p io β ζ)) v2 →
      (∃ g : Fin R → PowerSeries CC, v2 - v1 - (PowerSeries.X : PowerSeries CC) • g ∈ cL io β ζ ρ) ∧
      ∃ g : Fin R → PowerSeries CC, v3 - (3 : PowerSeries CC) • v2 + (2 : PowerSeries CC) • v1 -
        (PowerSeries.X ^ 2 : PowerSeries CC) • g ∈ Sat (cL io β ζ ρ)

def S_Cut : Prop := ∀ (M : Dat p) (lam ζ : Fin M.h → ℂ_[p]) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]), M.L1 → IsPrimePowerTorsionPoint p ζ → Matrix.vecMul lam M.N = 0 → M.N * M.N = M.N →
    (∀ σ ∈ M.act.G, semilinearSeriesAction₂ p M.act σ (OpenSubgroupModule.lg p lam) = OpenSubgroupModule.lg p lam) → c ≠ 0 → (∀ k, T0.WtF p M.act 1 (c k)) →
    (∀ i, T0.WtF p M.act 0 (b i)) →
    LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b) →
    (∀ a : Fin M.h → ℤ_[p], (∀ k, form (c k) a = 0) → ∀ i, form (b i) a = 0) →
    (m = 0 ∨ Submodule.span ℂ_[p] (Set.range c ∪ Set.range b) = ⊤) →
    ∀ μ r0 : ℝ, 0 < μ → ∃ (Γ : Finset G.CC) (r : Fin (m + 1) → ℝ), (∀ i, r0 ≤ r i) ∧ Gen (M.bt G c b) r ∧
      (leafModule p M lam ζ G.io (M.bt G c b)).Acts r Γ μ

def RowsToColumnsTransfer : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ)
    (Γ : Finset CC) (μ : ℝ), LeafAlmostInvariantDescent.Lin io L.β → Gen L.β r → L.w = Fin.cons 1 0 → (∀ i j, L.T i j ∈ HolomorphicFunctions L.β r) →
    (∀ i, L.d i ∈ HolomorphicFunctions L.β r) → L.d ≠ 0 → 1 ≤ μ * r 0 → L.Acts r Γ μ →
    ∃ Γ' : Finset CC, ∀ (ψ z : Fin R → PS m CC) (zz : ℕ → Fin R → LeafSeriesFractionField m CC), (∀ i, ψ i ∈ HolomorphicFunctions L.β r ∧ z i ∈ HolomorphicFunctions L.β r) →
      (fun i => (ik (ψ i) : LeafSeriesFractionField m CC)) ∈ L.W1 → ∑ i, L.d i * z i = 0 → zz 0 = (fun i => ik (z i)) →
      (∀ j i, sK m CC * zz (j + 1) i = EulerDerivationFractionField L.w (zz j i) + ∑ l, ik (L.T i l) * zz j l - zz j i) →
      ∃ K : ℝ, ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ' μ P B →
        NLe L.β r (P.sum fun j a => ik (MvPowerSeries.C a) * ∑ i, ik (ψ i) * zz j i) (K * B)

def HolomorphicEigenvectorExpansion : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (m h k k' : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (r r1 : Fin (m + 1) → ℝ) (μ K : ℝ) (Γ : Finset CC) (A : Matrix (Fin k) (Fin k) (PS m CC))
    (L : Matrix (Fin k') (Fin k) (PS m CC)) (v : ℕ → Fin k → PS m CC), m ≤ 1 → LeafAlmostInvariantDescent.Lin io β → Gen β r → Gen β r1 →
    (∀ i, r i ≤ r1 i) → 0 < μ → μ * r 0 < expConvergenceRadius p → (∀ i j, A i j ∈ HolomorphicFunctions β r1) → (∀ i j, L i j ∈ HolomorphicFunctions β r1) →
    (∀ j i, MvPowerSeries.X 0 * v (j + 1) i = WeightedEulerOperator (Fin.cons 1 0) (v j i) + (A *ᵥ v j) i) → (∀ j, L *ᵥ v j = 0) →
    (∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B → ∀ i,
      HLe β r1 (P.sum fun j a => MvPowerSeries.C a * v j i) (K * B)) →
    ∃ (q : ℕ) (w : Fin q → Fin k → PS m CC) (x : Fin q → CC) (a : Fin q → PS m CC),
      (∀ j, x j ∈ Γ ∧ a j ∈ HolomorphicFunctions β r ∧ (∀ i, w j i ∈ HolomorphicFunctions β r) ∧ L *ᵥ w j = 0 ∧
        ∀ i, WeightedEulerOperator (Fin.cons 1 0) (w j i) + (A *ᵥ w j) i = MvPowerSeries.C (x j) * MvPowerSeries.X 0 * w j i) ∧
      v 0 = ∑ j, a j • w j

def E1_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)), (∀ a, ‖io a‖ = ‖a‖) → W72.Lin io β → (∀ i j, Hol β (T i j)) →
    (∃ C : Matrix (Fin R) (Fin R) (PowerSeries CC), (∀ i j, Hol β (C i j)) ∧
      (1 - T) * T = (PowerSeries.X : PowerSeries CC) • C) →
    (∀ r0 : ℝ, ∃ r : ℝ, r0 ≤ r ∧ ∃ (q : ℕ) (w : Fin q → Fin R → PowerSeries CC) (x : Fin q → CC),
      (∀ j, (∀ i, IsHolomorphicOverRadius β r (w j i)) ∧ ∀ i, ThetaConnection T (w j) i = (1 + PowerSeries.C (x j) * PowerSeries.X) * w j i) ∧
      ∀ k : Fin R, (∃ a : Fin q → PowerSeries CC, (∀ j, IsHolomorphicOverRadius β r (a j)) ∧ (fun i => T i k) = ∑ j, a j • w j) ∧
        ∃ a : Fin q → PowerSeries CC, (∀ j, IsHolomorphicOverRadius β r (a j)) ∧
          (Pi.single k PowerSeries.X : Fin R → PowerSeries CC) = ∑ j, a j • w j) →
    ∃ x w, Split p β T x w

def CuspProjectorsExist : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingData p n act N U T δ ρ lam →
    ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
      [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (F : Subfield CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]),
      IsNonzeroWeightOneForm io N β → IsPrimePowerTorsionPoint p ζ → (∀ a, io a ∈ F) → (∀ a, β a ∈ F) →
      ∃ T' e, IsGradedKernelProjector F β (T.map (res p io β ζ)) (dL io β ζ δ) (cuspVectorOnLine io β ζ ρ) T' e

def GaussLineGradedMatrixExists : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingData p n act N U T δ ρ lam →
    ∀ (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin h → ℂ_[p]) (β : (Fin h → ℤ_[p]) → G.CC) (ζ : Fin h → ℂ_[p]), c ≠ 0 →
      (∀ k, WtF p act 1 (c k)) → LinearIndependent ℂ_[p] (fun k : {k : Fin g // c k ≠ 0} => c k) →
      β = (fun a => ∑ k, G.θ k * G.io (form (c k) a)) → IsPrimePowerTorsionPoint p ζ →
      ∃ T', Grd G.FF β (T.map (res p G.io β ζ)) (dL G.io β ζ δ) (cL G.io β ζ ρ) T'
def GaussLineGradedMatrixImplication : Prop := L1_Cut p → Stab_Cut p → S_Cut p → RowsToColumnsTransfer p → HolomorphicEigenvectorExpansion p → E1_Cut p → CuspProjectorsExist p → GaussLineGradedMatrixExists p

open Classical in
def Cmp_Cut : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingData p n act N U T δ ρ lam →
    ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
      [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β0 : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (F0 : Subfield CC)
      (T0 : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x0 : Fin R → CC) (w0 : Fin R → Fin R → PowerSeries CC)
      (L : Matrix (Fin R) (Fin R) CC), IsNonzeroWeightOneForm io N β0 → IsPrimePowerTorsionPoint p ζ →
      Grd F0 β0 (T.map (res p io β0 ζ)) (dL io β0 ζ δ) (cL io β0 ζ ρ) T0 → EigBasis p β0 T0 x0 w0 →
      (∀ k, L *ᵥ W72.ev0 (cuspVectorOnLine io β0 ζ ρ k) = 0) → ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧
      ∀ β1 : (Fin h → ℤ_[p]) → CC, IsNonzeroWeightOneForm io N β1 → (∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) →
      ∀ (F1 : Subfield CC) (T1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x1 : Fin R → CC)
        (w1 : Fin R → Fin R → PowerSeries CC),
      Grd F1 β1 (T.map (res p io β1 ζ)) (dL io β1 ζ δ) (cL io β1 ζ ρ) T1 → EigBasis p β1 T1 x1 w1 →
      ∀ y : CC, (Finset.univ.filter fun i => W72.IsNearModLattice β0 μ y (x1 i)).card =
          (Finset.univ.filter fun i => W72.IsNearModLattice β0 μ y (x0 i)).card ∧
        (ζ = 1 → (∀ v : Fin R → CC, L *ᵥ v = 0 →
            v ∈ Submodule.span CC (Set.range fun k => W72.ev0 (cuspVectorOnLine io β0 ζ ρ k))) →
          Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, W72.IsNearModLattice β0 μ y (x0 i) ∧ v = L *ᵥ W72.ev0 (w0 i)}) ≤
          Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, W72.IsNearModLattice β0 μ y (x1 i) ∧ v = L *ᵥ W72.ev0 (w1 i)}))

def C3_Cut : Prop := ∀ (q : ℕ) (la c : ℝ), 0 < c → ∃ C : ℝ, ∀ (Ψ : Type) [NormedField Ψ] [IsUltrametricDist Ψ]
    (k : ℕ) (D : Ψ →+ Ψ) (A : Matrix (Fin k) (Fin k) Ψ) (ε : Fin q → Fin k → Ψ) (x : Fin q → Ψ) (S : Finset (Fin q)),
    (∀ a b, D (a * b) = D a * b + a * D b) → (∀ a, ‖D a‖ ≤ la * ‖a‖) → (∀ i j, ‖A i j‖ ≤ la) → (∀ j, ‖x j‖ ≤ la) →
    LinearIndependent Ψ ε → (∀ j i, D (ε j i) + (A *ᵥ ε j) i = x j * ε j i) →
    (∀ i ∈ S, ∀ j ∈ S, x i = x j) → (∀ i ∈ S, ∀ j ∉ S, ∀ a, c * ‖a‖ ≤ ‖D a + (x j - x i) * a‖) →
    ∀ a : Fin q → Ψ, ‖∑ j ∈ S, a j • ε j‖ ≤ C * ‖∑ j, a j • ε j‖

end
end AbsoluteGrothendieck.ClosedSurfaceClasses
