import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound ClassesEqOnTorsionTranslates
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedGroupDataExist₂ : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  True ∧
  ∀ X : Ctx p, True ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T lam, IsMod X V d e R b ab D T lam) ∧
    ∀ M : Mod X, 2 ≤ M.R ∧ Nonempty (Pt M) ∧ True ∧
      True ∧
      ∀ z : Pt M, (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam ∧
          (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def GradedOrGrowthStatement : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B) (β : M'.B → z.G.CC),
    M'.V ≤ M.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → β = (fun a : M'.B => z.β (π a)) →
    Grd z.G.FF β (M'.T.map (onS z.G.io β)) (fun r : Fin M'.R => es (β (M'.ab (M'.b r))) - 1) (M'.CuspSpanOnLine z.G β)
      (M'.LineGradedSenMatrix z.G β) ∧
    (∀ ζ : Fin M'.h → ℂ_[p], TransportRankOne.IsPrimePowerTorsionPoint p ζ →
      Grd z.G.FF β (M'.T.map (TransportRankOne.res p z.G.io β ζ)) (M'.dz z.G β ζ) (M'.TranslateCuspSpan z.G β ζ) (M'.TranslateGradedSenMatrix z.G β ζ))

def TranslatesHaveSameClasses : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (β : M'.B → z.G.CC),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → β = (fun a : M'.B => z.β (π a)) →
    ∃ x : Fin M'.R → z.G.CC, (∃ w, EigBasis p β (M'.LineGradedSenMatrix z.G β) x w) ∧
      ∀ ζ : Fin M'.h → ℂ_[p], TransportRankOne.IsPrimePowerTorsionPoint p ζ → ∃ w, EigBasis p β (M'.TranslateGradedSenMatrix z.G β ζ) x w

open Classical in
def ClassesOfPoint : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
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
    ∀ x, z.RepresentsMarkedClass₂ x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

def Lift {X : Ctx p} {M : Mod X} (z : Pt M) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → X.F)
    (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC) (w : Fin M.R → PowerSeries z.G.CC) : Prop :=
  ∀ r, w r = ∑ t, h t * onZ z.G.io z.β (M.D (s t) r)

def DualityThetaCompatibility : Prop := ∀ (X : Ctx p) (M : Mod X) act c up U, Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U → IsFreeSenModule p M.d M.e M.R act c up U M.T →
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

def MarkedSectionGivesBlock₂ : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.RepresentsMarkedClass₂ x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

def KernelClassesInvariant : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ y : z.G.CC,
    Module.finrank z.G.CC (KK (fun a => z.β (π a)) (M'.LineGradedSenMatrix z.G fun a => z.β (π a))
      (fun r => M'.ab (M'.b r)) y) = z.m y

def StepProperties : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (z' : Pt M') (s : Step z z'),
    (∃ μ0 : ℝ, 0 < μ0 ∧ z.Sep s.k μ0) ∧
    (∃ C : ℝ, ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C) ∧
    (z.Level → ∀ᶠ N in atTop, (s.pt N).Level)

def TransportPreservesMultiplicity : Prop := ∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (z : Pt M) (z1 : Pt M1) (t : Tr z z1)
    (x : z.G.CC), z1.m (t.map x) = z.m x ∧ (z.RepresentsMarkedClass₂ x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k))

def OldEtaComponentsGrowthBound : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ c : ℝ, ∀ (z : Pt M) (M' : Mod X) (z' : Pt M') (s : Step z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).RepresentsMarkedClass₂ x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0
