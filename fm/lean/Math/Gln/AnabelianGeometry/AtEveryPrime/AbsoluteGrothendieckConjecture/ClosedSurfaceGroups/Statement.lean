import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ClosedGroupDataExistAtEveryPrime : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ B : BaseAtEveryPrime p, AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → ∃ X : CtxAtEveryPrime p, X.toBaseAtEveryPrime = B ∧ X.P.n = 1) ∧
  ∀ X : CtxAtEveryPrime p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : ModAtEveryPrime X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V.comap X.pr) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p (V.comap X.pr) R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → 
      ∃ D T, Up.L0.IsModAtEveryPrime X.P (V.comap X.pr) d e R b (fun y => ab (X.pr y)) D T) ∧
    ∀ M : ModAtEveryPrime X, 2 ≤ M.R ∧ Nonempty (PtAtEveryPrime M) ∧ (∀ A : ArithAtEveryPrime X.toBaseAtEveryPrime, M.IsFull → ∃ z : PtAtEveryPrime M, z.Alg A) ∧
      (∀ (M' : ModAtEveryPrime X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : PtAtEveryPrime M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₂ 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ (Pair p X.P.ρ M.up.V act M.up.ab ∧
            IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U) ∧
          Bare p M.d M.e M.FreeModuleRank act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

open Classical in
def ClassesOfPointAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β M.δ (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β M.δ (w i) = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) ∧
    (∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) ∧
    (∃ XX, z.Reps XX) ∧ (∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R) ∧
    (∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1) ∧
    (∀ x, FiniteDimensional z.G.CC (z.K x) ∧
      (∀ w, w ∈ z.K x ↔ IsEig z.β z.T x w ∧ dd z.β M.δ w = 0) ∧
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + Module.finrank z.G.CC (z.CuspSectionSpace x) + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.Cl x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₂ 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

open Classical in
def CuspStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X),
    (∃ (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V), MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y) ∧
    ∀ (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y →
      2 * g = M.R + 1 ∧ M.FreeModuleRank = M.R + n ∧ n = M.V.index * X.P.n ∧
      SurfSys p M.V g (fun i => ⟨X.pr (α i), (M.hV _).1 (α i).2⟩) (fun i => ⟨X.pr (β i), (M.hV _).1 (β i).2⟩) ∧
      (∀ f, (y f : X.P.F) ∈ Up.L0.Rad X.P.x) ∧
      M.C = Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (y f)) ∧
      LinearIndependent (padicIntMvPowerSeries p M.h) (fun f => M.D (y f)) ∧
      ∀ z : PtAtEveryPrime M, ∃ (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.P.F) (H : Subgroup (padicInertiaSubgroup p))
        (xc : Fin n → z.G.CC) (w : Fin n → Fin M.FreeModuleRank → PowerSeries z.G.CC), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
        (∀ f, xc f = ∑ j, z.G.θ j * z.G.io (a f j)) ∧ (∀ f r, w f r = onZ z.G.io z.β (M.D (y f) r)) ∧
        (∀ f, ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H → t f σ ∈ M.up.V ∧
          X.P.ρ σ (y f) ∈ Cyc (t f σ * y f * (t f σ)⁻¹) ∧
          M.D (X.P.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.up.ab (t f σ))) • M.D (y f) ∧ ∀ j, form (z.c j) (M.up.ab (t f σ)) =
            chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a f j - a f j) ∧
        (∀ f, w f ∈ z.K (xc f) ∧ z.eta (xc f) = 0) ∧ LinearIndependent (PowerSeries z.G.CC) w ∧
        z.C = Submodule.span (PowerSeries z.G.CC) (Set.range w) ∧
        (∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ →
          z.Cv ψ = Submodule.span z.G.CC (Set.range fun f r => val z.β ψ (w f r)) ∧
          (ψ ≠ 1 → LinearIndependent z.G.CC fun f r => val z.β ψ (w f r))) ∧
        ∀ x, z.CuspSectionSpace x = Submodule.span z.G.CC {v | ∃ f, Eqv z.β (xc f) x ∧ v = es (x - xc f) • w f} ∧
          Module.finrank z.G.CC (z.CuspSectionSpace x) = (Finset.univ.filter fun f => Eqv z.β (xc f) x).card ∧
          (∀ v ∈ z.K x, ∀ c : PowerSeries z.G.CC, c ≠ 0 → c • v ∈ z.C → v ∈ z.CuspSectionSpace x) ∧
          (∀ k, z.CuspSectionSpace x ≤ z.TorsionCuspidalSections k x ∧ z.TorsionCuspidalSections k x ≤ z.ConstantCoeffKernelModCusps x) ∧
          ∀ v : Fin M.FreeModuleRank → PowerSeries z.G.CC, (∀ r, Hol z.β (v r)) → dd z.β M.δ v = 0 →
            (∃ c : PowerSeries z.G.CC, c ≠ 0 ∧
              c • (ThetaConnection z.T v - (1 + PowerSeries.C x * PowerSeries.X) • v) ∈ z.C) →
            ∃ v0 ∈ z.K x, ∃ c : PowerSeries z.G.CC, c ≠ 0 ∧ c • (v - v0) ∈ z.C

def LiftAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → X.P.F)
    (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC) (w : Fin M.FreeModuleRank → PowerSeries z.G.CC) : Prop :=
  ∀ r, w r = ∑ t, h t * onZ z.G.io z.β (M.D (s t) r)

def ClassDualityAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.P.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ), MarkSys p α β y →
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y →
    s = Sum.elim (fun i => (α i : X.P.F)) (Sum.elim (fun i => (β i : X.P.F)) fun c => (y c : X.P.F)) →
    (∀ t, u t = expSeriesUnit (z.β (M.up.ab (s t)))) →
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w, ∃ h, LiftAtEveryPrime p z s h w) ∧
    (∀ h, LiftAtEveryPrime p z s h 0 → ∃ f : PowerSeries z.G.CC, h = f • ProPSurfaceGroupDuality.rho u) ∧
    ∃ pr : z.G.CC → z.G.CC → (Fin M.FreeModuleRank → PowerSeries z.G.CC) → (Fin M.FreeModuleRank → PowerSeries z.G.CC) → z.G.CC,
      (∀ x x', ∀ w ∈ z.K x, ∀ w' ∈ z.K x', (∀ h h', LiftAtEveryPrime p z s h w → LiftAtEveryPrime p z s h' w' →
        ProPSurfaceGroupDuality.bf u h (fun t => PowerSeries.rescale (-1) (h' t)) =
          PowerSeries.C (pr x x' w w') * PowerSeries.X * es (x - x')) ∧
        (¬ Eqv z.β x x' → pr x x' w w' = 0)) ∧
      ∀ x, (∀ w ∈ z.K x, (∀ w' ∈ z.K x, pr x x w w' = 0) ↔ w ∈ z.CuspSectionSpace x) ∧
        (∀ w ∈ z.K x, ∀ w' ∈ z.K x, pr x x w w' = pr x x w' w) ∧
        ∀ w ∈ z.ConstantCoeffKernelModCusps x, ∀ w' ∈ z.ConstantCoeffKernelModCusps x, pr x x w w' = 0

def KernelClassesInvariantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ (y : z.G.CC)
      (K C : Submodule z.G.CC (Fin M'.FreeModuleRank → PowerSeries z.G.CC)),
    K = KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ y →
    C = (Submodule.span (PowerSeries z.G.CC) ((fun (v : X.P.F) (r : Fin M'.FreeModuleRank) =>
      onZ z.G.io (fun a => z.β (π a)) (M'.D v r)) '' (Up.L0.Rad X.P.x : Set X.P.F))).restrictScalars z.G.CC →
    Module.finrank z.G.CC K = Module.finrank z.G.CC (z.K y) ∧
      Module.finrank z.G.CC ↥(K ⊓ C) = Module.finrank z.G.CC (z.CuspSectionSpace y)

def StepsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), z.Alg A → ∀ k : ℕ,
    ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = k ∧ M'.IsFull ∧ z'.Alg A ∧ (M.IsFull → s.Stab M.V)

def StepPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    (∃ μ0 : ℝ, 0 < μ0 ∧ z.Sep s.k μ0) ∧
    (∃ C : ℝ, ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C) ∧
    (z.Level → ∀ᶠ N in atTop, (s.pt N).Level)

def DeepAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : Prop :=
  M.IsFull ∧ M.Perfect ∧ ∃ (M0 : ModAtEveryPrime X) (k : ℕ), M0.IsFull ∧ 1 ≤ k ∧ M0.IsModPowerKernel k M.V

def MultiplicityDropsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), DeepAtEveryPrime p M → ∃ k0 : ℕ,
    ∀ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      ∀ x', (s.pt N).Cl x' → (s.pt N).eta x' = 0 → ∃ x, z.Cl x ∧ z.eta x = 0 ∧ (s.pt N).m x' < z.m x

def FamilyContainsLevelAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (Q : (M : ModAtEveryPrime X) → PtAtEveryPrime M → Prop),
    (∀ M z, Q M z → DeepAtEveryPrime p M ∧ ∀ᶠ k in atTop, ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
      s.k = k ∧ M'.IsFull ∧ s.Stab M.V ∧ ∀ᶠ N in atTop, Q M' (s.pt N)) →
    ∀ M z, Q M z → ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M'), Q M' z' ∧ z'.Level

def TransportPreservesMultiplicityAtEveryPrime : Prop := ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (t : TrAtEveryPrime z z1)
    (x : z.G.CC), z1.m (t.map x) = z.m x ∧ (z.Cl x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k))

def TransportMatrixModCuspsAtEveryPrime : Prop := ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (t : TrAtEveryPrime z z1),
    (∀ x, z1.ky (t.map x) = z.ky x ∧ ∀ k, z1.jk k (t.map x) = z.jk k x) ∧
    ∃ (Φ : Matrix (Fin M1.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M1.h))
      (S : (Fin M.FreeModuleRank → PowerSeries z.G.CC) → Fin M1.FreeModuleRank → PowerSeries z1.G.CC),
      (∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = t.y.φ (X.pr v) →
        M1.D v1 - Φ.mulVec (fun r => psh p (fun i => t.y.q (Pi.single i 1)) (M.D v r)) ∈ M1.C) ∧
      (∀ w, S w = (Φ.map (onZ z1.G.io z1.β)).mulVec fun r =>
        PowerSeries.rescale (z1.G.io (chi p t.y.σ)) (PowerSeries.map (t.γ : z.G.CC →+* z1.G.CC) (w r))) ∧
      ∀ x, (∀ w ∈ z.K x, ∃ w1 ∈ z1.K (t.map x), S w - w1 ∈ z1.C ∧ (w1 ∈ z1.CuspSectionSpace (t.map x) ↔ w ∈ z.CuspSectionSpace x)) ∧
        ∀ w1 ∈ z1.K (t.map x), ∃ w ∈ z.K x, S w - w1 ∈ z1.C

def OneCaseStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∃ (X1 : CtxAtEveryPrime p) (j : X1.F →* X.F), X1.P.n = 1 ∧ Continuous j ∧ Function.Injective j ∧ j.range = V ∧
      X1.H0 ≤ X.H0 ∧ (∀ c, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X1.P.ρ (X1.P.x c)) ∧
      ∀ (τ1 : X1.H0) (τ : X.H0), (τ1 : padicInertiaSubgroup p) = τ → ∀ v, j (X1.ρ τ1 v) = X.ρ τ (j v)

def ConstantClassDimensionBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : z.G.CC), DeepAtEveryPrime p M → z.Cl x → z.eta x = 0 →
    z.m x ≤ 2 * z.ky x ∧ ∃ k0 : ℕ, ∀ k, k0 ≤ k → 2 * z.jk k x < z.m x

def TransportsAndPairsExistAtEveryPrime : Prop :=
  (∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (y : SymAtEveryPrime M M1) N, y.Lat z z1 N →
    ∃ t : TrAtEveryPrime z z1, t.y = y ∧ t.N = N) ∧
  ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X),
    (∀ v : X.F, M.IsFull → (∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) → ∃ y : SymAtEveryPrime M M, y.Conj v) ∧
    (∀ (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (v : X.F) (σ : A.G1), M.IsFull → (∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) →
      ∃ y : SymAtEveryPrime M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹) ∧
    ∀ z : PtAtEveryPrime M,
      (∀ v ∈ M.V, ∀ δ : z.G.De, ∃ t : TrAtEveryPrime z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧
        ∀ x, t.map x = δ.1 x + z.β (M.ab v)) ∧
      ∀ (M' M1 M1' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (z1 : PtAtEveryPrime M1) (z1' : PtAtEveryPrime M1') (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1'),
        (∀ (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1') N', y'.σ = t.y.σ → (∀ v ∈ M'.V, y'.φ v = t.y.φ v) →
          y'.Lat z' z1' N' → s.Blk s1 N' → ∃ t' : TrAtEveryPrime z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t') ∧
        (∀ (y' : SymAtEveryPrime M' M1') N' (n : ℕ), y'.Lat z' z1' N' → s.Blk s1 N' → y'.Lat (s.pt n) (s1.pt n) N') ∧
        ∀ᶠ n in atTop, ∀ (t : TrAtEveryPrime z z1) (t' : TrAtEveryPrime (s.pt n) (s1.pt n)) (v : X.F), t'.y.Conj v →
          (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' → (s.scale n).Clu x' κ →
            (s1.scale n).Clu (t'.map x') (t.map κ)

def OldEtaComponentsGrowthBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ c : ℝ, ∀ (z : PtAtEveryPrime M) (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).Cl x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
