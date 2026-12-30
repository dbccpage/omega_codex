import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val EigBasis Split ThetaConnection IsEig shift chi form dZ GaussField₂ onS es toV Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField DatAtEveryPrime LeafModule₂ LogarithmicVectorField zA WtF HolomorphicFunctions HLe NLe PLe Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure IsCuspSplittingDataAtEveryPrime {h R f : ℕ} (n : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))
    (δ : Fin R → Fin h → ℤ_[p]) (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) (lam : Fin h → ℂ_[p]) : Prop where
  rk : R = n + f + 1
  p3 : 2 ≤ p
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

def IsCuspSplittingDataAtEveryPrime.dat (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam) : DatAtEveryPrime p :=
  { h := h, R := R, f := f, n := n, rk := H.rk, p3 := H.p3, act := act, lat := H.lat, cont := H.cont, N := N,
    ht := H.ht, sen := H.sen, U := U, mod := H.mod, T := T, T_hol := H.T_hol, T_bd := H.T_bd, T_eq := H.T_eq,
    δ := δ, δ_span := H.δ_span, d_act := H.d_act, d_th := H.d_th, ρ := ρ, d_ρ := H.d_ρ, ρ_act := H.ρ_act,
    ρ_th := H.ρ_th, ρ_uni := H.ρ_uni }

end

def leafModuleAtEveryPrime (M : DatAtEveryPrime p) (lam ζ : Fin M.h → ℂ_[p]) {CC : Type} [NontriviallyNormedField CC] {m : ℕ}
    (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) : LeafModule₂ p CC m M.h M.R M.f :=
  { M.lfF (shift p ζ) io β (Fin.cons 1 0) with
    T := (M.lfF (shift p ζ) io β (Fin.cons 1 0)).T + Matrix.diagonal fun _ => onL io β (OpenSubgroupModule.lg p lam) }

def Mark_Cut_atEveryPrime : Prop := ∀ (X : Up.L0.CtxAtEveryPrime p) (M : Up.L0.ModAtEveryPrime X),
    ∃ (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V), MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y

def Dat_Cut_atEveryPrime : Prop := ∀ (X : Up.L0.CtxAtEveryPrime p) (M : Up.L0.ModAtEveryPrime X) (act : OpenInertiaAction p M.h)
    (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)), Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U →
    IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Up.L0.Rad X.x : Set X.F)) M.lam →
    ∀ (g f : ℕ) (α β : Fin g → M.V) (y : Fin f → M.V), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    ∃ (n : ℕ) (act' : OpenInertiaAction p M.h) (N : Matrix (Fin M.h) (Fin M.h) ℂ_[p]), act'.G ≤ act.G ∧
      (∀ σ ∈ act'.G, act' σ = act σ) ∧
      (∀ t u, isLogHodgeTateDecomposition p M.d M.e c up t u → ∀ F, LogarithmicVectorField p N F = senDerivation₂ p M.d M.e c t F) ∧
      IsCuspSplittingDataAtEveryPrime p n act' N U M.T (fun r => M.ab (M.b r)) (fun k => M.D (y k)) M.lam ∧
      Submodule.span (padicIntMvPowerSeries p M.h) (M.D '' (Up.L0.Rad X.x : Set X.F)) =
        Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun k => M.D (y k)) ∧
      (∀ j, WtF p act' 1 fun i => c j (Pi.single i 1)) ∧ ∀ l, WtF p act' 0 fun i => up l (Pi.single i 1)

def Gen_Cut_atEveryPrime : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam →
    ∀ ζ : Fin h → ℂ_[p], IsPrimePowerTorsionPoint p ζ → ∃ y : Fin R → padicComplexPowerSeries p h, ∀ k : ℕ,
    ∃ (q : ℕ) (v : Fin q → Fin R → padicComplexPowerSeries p h) (w : Fin q → ℕ), (∀ l, w l ≤ 1) ∧
      (∀ v' : Fin R → padicComplexPowerSeries p h, ∃ b : Fin q → padicComplexPowerSeries p h, VanishesToOrderModuloSpan p (Set.range ρ) ζ k (v' - ∑ l, b l • v l)) ∧
      ∀ l, VanishesToOrderModuloSpan p (Set.range ρ) ζ k (OpenSubgroupModule.SenOperatorOnVectors p N (T.map (shift p ζ)) (v l) + OpenSubgroupModule.lg p lam • v l -
        dz p δ ζ (v l) • y - (w l : padicComplexPowerSeries p h) • v l)

def L1_Cut_atEveryPrime : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam), H.dat.L1

def Stab_Cut_atEveryPrime : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC)
      (ζ : Fin h → ℂ_[p]), IsNonzeroWeightOneForm io N β → IsPrimePowerTorsionPoint p ζ → ∀ v0 v1 v2 v3 : Fin R → PowerSeries CC,
      dL io β ζ δ ⬝ᵥ v0 = 0 → v1 = ThetaConnection (T.map (res p io β ζ)) v0 → v2 = ThetaConnection (T.map (res p io β ζ)) v1 →
      v3 = ThetaConnection (T.map (res p io β ζ)) v2 →
      (∃ g : Fin R → PowerSeries CC, v2 - v1 - (PowerSeries.X : PowerSeries CC) • g ∈ cL io β ζ ρ) ∧
      ∃ g : Fin R → PowerSeries CC, v3 - (3 : PowerSeries CC) • v2 + (2 : PowerSeries CC) • v1 -
        (PowerSeries.X ^ 2 : PowerSeries CC) • g ∈ Sat (cL io β ζ ρ)

def S_Cut_atEveryPrime : Prop := ∀ (M : DatAtEveryPrime p) (lam ζ : Fin M.h → ℂ_[p]) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]), M.L1 → IsPrimePowerTorsionPoint p ζ → Matrix.vecMul lam M.N = 0 → M.N * M.N = M.N →
    (∀ σ ∈ M.act.G, semilinearSeriesAction₂ p M.act σ (OpenSubgroupModule.lg p lam) = OpenSubgroupModule.lg p lam) → c ≠ 0 → (∀ k, T0.WtF p M.act 1 (c k)) →
    (∀ i, T0.WtF p M.act 0 (b i)) →
    LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b) →
    (∀ a : Fin M.h → ℤ_[p], (∀ k, form (c k) a = 0) → ∀ i, form (b i) a = 0) →
    (m = 0 ∨ Submodule.span ℂ_[p] (Set.range c ∪ Set.range b) = ⊤) →
    ∀ μ r0 : ℝ, 0 < μ → ∃ (Γ : Finset G.CC) (r : Fin (m + 1) → ℝ), (∀ i, r0 ≤ r i) ∧ Gen (M.bt G c b) r ∧
      (leafModuleAtEveryPrime p M lam ζ G.io (M.bt G c b)).Acts r Γ μ

def CuspProjectorsExistAtEveryPrime : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam →
    ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
      [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (F : Subfield CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]),
      IsNonzeroWeightOneForm io N β → IsPrimePowerTorsionPoint p ζ → (∀ a, io a ∈ F) → (∀ a, β a ∈ F) →
      ∃ T' e, IsGradedKernelProjector F β (T.map (res p io β ζ)) (dL io β ζ δ) (cuspVectorOnLine io β ζ ρ) T' e

def GaussLineGradedMatrixExistsAtEveryPrime : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam →
    ∀ (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin h → ℂ_[p]) (β : (Fin h → ℤ_[p]) → G.CC) (ζ : Fin h → ℂ_[p]), c ≠ 0 →
      (∀ k, WtF p act 1 (c k)) → LinearIndependent ℂ_[p] (fun k : {k : Fin g // c k ≠ 0} => c k) →
      β = (fun a => ∑ k, G.θ k * G.io (form (c k) a)) → IsPrimePowerTorsionPoint p ζ →
      ∃ T', Grd G.FF β (T.map (res p G.io β ζ)) (dL G.io β ζ δ) (cL G.io β ζ ρ) T'

def GaussLineGradedMatrixImplicationAtEveryPrime : Prop := L1_Cut_atEveryPrime p → Stab_Cut_atEveryPrime p → S_Cut_atEveryPrime p → RowsToColumnsTransfer p → HolomorphicEigenvectorExpansion p → E1_Cut p → CuspProjectorsExistAtEveryPrime p → GaussLineGradedMatrixExistsAtEveryPrime p

open Classical in
def Cmp_Cut_atEveryPrime : Prop := ∀ (h R f n : ℕ) (act : OpenInertiaAction p h) N U (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) δ
    (ρ : Fin f → Fin R → padicIntMvPowerSeries p h) lam, IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam →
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

end

end AbsoluteGrothendieck.ClosedSurfaceClasses
