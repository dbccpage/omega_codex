import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedGroupDataExistAtEveryPrime : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  True ∧
  ∀ X : CtxAtEveryPrime p, True ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsModAtEveryPrime X V d e R b ab D T) ∧
    ∀ M : ModAtEveryPrime X, 2 ≤ M.R ∧ Nonempty (PtAtEveryPrime M) ∧ True ∧
      True ∧
      ∀ z : PtAtEveryPrime M, (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

open Classical in
def ClassesOfPointAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) ∧
    (∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) ∧
    (∃ XX, z.Reps XX) ∧ (∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R) ∧
    (∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1) ∧
    (∀ x, FiniteDimensional z.G.CC (z.K x) ∧
      (∀ w, w ∈ z.K x ↔ IsEig z.β z.T x w ∧ dd z.β (fun r => M.ab (M.b r)) w = 0) ∧
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.RepresentsMarkedClass x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

def LiftAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → X.F)
    (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC) (w : Fin M.R → PowerSeries z.G.CC) : Prop :=
  ∀ r, w r = ∑ t, h t * onZ z.G.io z.β (M.D (s t) r)

def DualityThetaCompatibilityAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) act c up U, Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U → Bare p M.d M.e M.R act c up U M.T →
    ∀ t u0, isLogHodgeTateDecomposition p M.d M.e c up t u0 → ∀ (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V)
      (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (padicComplexPowerSeries p M.h)ˣ), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)) →
    (∀ j, (u j : padicComplexPowerSeries p M.h) = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (M.ab (s j)))) →
    ∀ (v v' : Fin M.R → padicComplexPowerSeries p M.h) (h h' k k' : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h),
      ProPSurfaceGroupDuality.bd u ⬝ᵥ h = 0 → ProPSurfaceGroupDuality.bd u ⬝ᵥ h' = 0 →
      (∀ r, v r = ∑ j, h j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      (∀ r, v' r = ∑ j, h' j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      (∀ r, senDerivation₂ p M.d M.e c t (v r) + M.T.mulVec v r = ∑ j, k j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      (∀ r, senDerivation₂ p M.d M.e c t (v' r) + M.T.mulVec v' r =
        ∑ j, k' j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      senDerivation₂ p M.d M.e c t (ProPSurfaceGroupDuality.bf u h (groupInversionSubst p ∘ h')) + ProPSurfaceGroupDuality.bf u h (groupInversionSubst p ∘ h') =
        ProPSurfaceGroupDuality.bf u k (groupInversionSubst p ∘ h') + ProPSurfaceGroupDuality.bf u h (groupInversionSubst p ∘ k')

def KernelClassesInvariantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ y : z.G.CC,
    Module.finrank z.G.CC (KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a)))
      (fun r => M'.ab (M'.b r)) y) = z.m y

def StepPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    (∃ μ0 : ℝ, 0 < μ0 ∧ z.Sep s.k μ0) ∧
    (∃ C : ℝ, ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C) ∧
    (z.Level → ∀ᶠ N in atTop, (s.pt N).Level)

def OldEtaComponentsGrowthBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ c : ℝ, ∀ (z : PtAtEveryPrime M) (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).RepresentsMarkedClass x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
