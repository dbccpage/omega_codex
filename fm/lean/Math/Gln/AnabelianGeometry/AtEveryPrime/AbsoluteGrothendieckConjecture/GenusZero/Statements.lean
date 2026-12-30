import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroDataExistAtEveryPrime : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c0 : Fin n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → Good p ρ) ∧
  ∀ X : CtxAtEveryPrime p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : ModAtEveryPrime X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsModAtEveryPrime X V d e R b ab D T) ∧
    ∀ M : ModAtEveryPrime X, 2 ≤ M.R ∧ Nonempty (PtAtEveryPrime M) ∧ (∀ A : ArithAtEveryPrime X, M.IsFull → ∃ z : PtAtEveryPrime M, z.Alg A) ∧
      (∀ (M' : ModAtEveryPrime X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : PtAtEveryPrime M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def LeafBaseOverGaussFieldAtEveryPrime : Prop := 2 ≤ p → ∀ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → ∀ (g : ℕ) (G : GaussField₂ p g) (ι : Fin (d + 1) ↪ Fin g),
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : MulSemiringAction Γ G.CC)
      (S : W4Base p G.CC Γ) (O : openImageBaseOver d e act c up S),
      O.io = G.io ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables ∧ S.F' = G.FF ∧
      (∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = G.θ (ι j) / G.θ (ι 0)) ∧
      (∀ (γ : Γ) k, γ • G.θ k = G.θ k) ∧
      ∀ (σ : RingAut G.CC) (u : padicInertiaSubgroup p), u ∈ O.res.range → G.IsIsometricAutomorphismOver σ u → ∃ γ : Γ, O.res γ = u ∧ ∀ a, γ • a = σ a

def EigenvectorStatementAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (m : Fin R → padicIntMvPowerSeries p (d + 1 + e)) (k : ℕ)
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, auxiliaryActionDatum p act U σ m = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ ^ k) * th p (y σ)) • m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (i : Fin R),
      ThetaConnection (T.map (onS io (beta p io t c))) (fun r => onZ io (beta p io t c) (m r)) i =
        ((k : PowerSeries CC) + PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X) *
          onZ io (beta p io t c) (m i)

def ThetaEigenvalueOnJetsAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearVectorAction₂ p act U σ v r) =
      chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I (v r)) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ r I, multiIndexTotalDegree I ≤ k →
      MvPowerSeries.coeff I (senDerivation₂ p d e c t (v r) + T.mulVec v r) = (w : ℂ_[p]) * MvPowerSeries.coeff I (v r)

def SenOperatorChangeOfSectionAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', Bare p d e R act c up U T →
    Bare p d e R act c up U' T' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC),
      (∃ r, beta p io t c (δ r) ≠ 0) → ∀ w : Fin R → PowerSeries CC, dd (beta p io t c) δ w = 0 → ∀ i,
      ThetaConnection (T'.map (onS io (beta p io t c))) w i = ThetaConnection (T.map (onS io (beta p io t c))) w i +
        PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X * w i

def TwistedActionsDiscIdentityAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', Bare p d e R act c up U T →
    Bare p d e R act c up U' T' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∃ a0 : Fin e → ℂ_[p], ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      ∑ r, v r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r)) - 1) = 0 → δ ≠ 0 → ∀ i,
      T'.mulVec v i = T.mulVec v i +
        (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) * v i

def FreeModuleSplittingOnSigmaAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (g : ℕ) (G : GaussField₂ p g) (ι : Fin (d + 1) ↪ Fin g), ∃ x w,
      EigBasis p (beta p G.io (fun j => G.θ (ι j)) c) (T.map (onS G.io (beta p G.io (fun j => G.θ (ι j)) c))) x w

def SplittingOnTorsionTranslatesAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (d0 g : ℕ) (G : GaussField₂ p g) (ι0 : Fin (d0 + 1) ↪ Fin g) (ι : Fin (d0 + 1) ↪ Fin (d + 1)),
    (∀ la : Fin (d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0) →
    ∀ ζ : Fin (d + 1 + e) → ℂ_[p], (∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) → ∃ x w,
      EigBasis p (beta p G.io (fun j => G.θ (ι0 j)) fun j => c (ι j))
        (T.map fun f => onS G.io (beta p G.io (fun j => G.θ (ι0 j)) fun j => c (ι j)) (shift p ζ f)) x w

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
    ∀ x, z.Cl x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

def LiftAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → X.F)
    (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC) (w : Fin M.R → PowerSeries z.G.CC) : Prop :=
  ∀ r, w r = ∑ t, h t * onZ z.G.io z.β (M.D (s t) r)

def ClassDualityAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ), MarkSys p α β y →
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y → M.Perfect →
    s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)) →
    (∀ t, u t = expSeriesUnit (z.β (M.ab (s t)))) →
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w, ∃ h, LiftAtEveryPrime p z s h w) ∧
    (∀ h, LiftAtEveryPrime p z s h 0 → ∃ f : PowerSeries z.G.CC, h = f • ProPSurfaceGroupDuality.rho u) ∧
    ∃ pr : z.G.CC → z.G.CC → (Fin M.R → PowerSeries z.G.CC) → (Fin M.R → PowerSeries z.G.CC) → z.G.CC,
      (∀ x x', ∀ w ∈ z.K x, ∀ w' ∈ z.K x', (∀ h h', LiftAtEveryPrime p z s h w → LiftAtEveryPrime p z s h' w' →
        ProPSurfaceGroupDuality.bf u h (fun t => PowerSeries.rescale (-1) (h' t)) =
          PowerSeries.C (pr x x' w w') * PowerSeries.X * es (x - x')) ∧
        (¬ Eqv z.β x x' → pr x x' w w' = 0)) ∧
      ∀ x, (∀ w ∈ z.K x, (∀ w' ∈ z.K x, pr x x w w' = 0) → w = 0) ∧
        (∀ w ∈ z.K x, ∀ w' ∈ z.K x, pr x x w w' = pr x x w' w) ∧
        ∀ w ∈ z.KY x, ∀ w' ∈ z.KY x, pr x x w w' = 0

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

def GenusZeroSectionGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

open Classical in
def RankAdditivityAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R R'' q : ℕ) act c up U T U'' T'', Bare p d e R act c up U T →
    Bare p d e R'' act c up U'' T'' → ∀ (H : Subgroup (padicInertiaSubgroup p))
      (Φ : Matrix (Fin R'') (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (m : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e))
      (y : Fin q → padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin q → Fin (d + 1) → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ v, Φ.mulVec (auxiliaryActionDatum p act U σ v) = auxiliaryActionDatum p act U'' σ (Φ.mulVec v)) → Function.Surjective Φ.mulVec →
    LinearIndependent (padicIntMvPowerSeries p (d + 1 + e)) m →
    (∀ v, Φ.mulVec v = 0 ↔ v ∈ Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) (Set.range m)) →
    (∀ i, ∀ σ ∈ H, auxiliaryActionDatum p act U σ (m i) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (y i σ)) • m i ∧
      ∀ j, c j (toV p (y i σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a i j - a i j) →
    ∀ (g : ℕ) (G : GaussField₂ p g) (ι : Fin (d + 1) ↪ Fin g) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC),
      β = beta p G.io (fun j => G.θ (ι j)) c → ∀ x : G.CC,
      Module.finrank G.CC (Eig β (T.map (onS G.io β)) x) = Module.finrank G.CC (Eig β (T''.map (onS G.io β)) x) +
        (Finset.univ.filter fun i => Eqv β (∑ j, G.θ (ι j) * G.io (a i j)) x).card

def ClassesEqOnTorsionTranslatesAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (d0 : ℕ) (G : GaussField₂ p (d0 + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)),
    (∀ la : Fin (d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0) →
    ∃ x, ∀ ζ : Fin (d + 1 + e) → ℂ_[p], (∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) → ∃ w,
      EigBasis p (beta p G.io G.θ fun j => c (ι j))
        (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ f)) x w

def KernelClassesInvariantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ y : z.G.CC,
    Module.finrank z.G.CC (KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a)))
      (fun r => M'.ab (M'.b r)) y) = z.m y

def StepsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), z.Alg A → ∀ k : ℕ,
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

def TransportsAndPairsExistAtEveryPrime : Prop :=
  (∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (y : SymAtEveryPrime M M1) N, y.Lat z z1 N →
    ∃ t : TrAtEveryPrime z z1, t.y = y ∧ t.N = N) ∧
  ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X),
    (∀ v : X.F, M.IsFull → (∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) → ∃ y : SymAtEveryPrime M M, y.Conj v) ∧
    (∀ (A : ArithAtEveryPrime X) (v : X.F) (σ : A.G1), M.IsFull → (∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) →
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

def NoUniversalUnramifiedNormAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ y : X.F,
    (∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) →
    ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∀ l, IsHom p W l → l y = 0

def CofinalityStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ℕ → ModAtEveryPrime X) (k : ℕ → ℕ),
    (∀ j, (M j).IsFull ∧ (∃ z : PtAtEveryPrime (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V) →
    ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∃ j, (M j).V ≤ W

def LevelEtaRankOneAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ x, z.Cl x →
    (∃ (r : z.G.CC) (y : Fin M.h → z.G.CC), r ≠ 0 ∧ ∀ i k, z.eta x i k = r * y i * z.G.frm (z.c k) y) ∧
    ∀ Q : z.G.De → Prop, z.G.HoldsOnOpenGaussSubgroup Q → ∃ σ τ, Q σ ∧ Q τ ∧ LinearIndependent ℤ_[p] ![z.P x σ, z.P x τ]

def IsChowAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (δ : ℕ)
    (Ch : MvPolynomial (Fin (M.d + 1) ⊕ Fin (M.d + 1)) ℂ_[p]) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) ∧
  (∀ f : MvPolynomial (Fin (M.d + 1)) ℂ_[p], MvPolynomial.rename Sum.inl f ∣ Ch → IsUnit f) ∧
  ∃ (c : z.G.CC) (y : Fin δ → Fin (M.d + 1) → z.G.CC), c ≠ 0 ∧ (∀ i, z.IsVisible₂ (y i)) ∧
    (∀ y', z.IsVisible₂ y' → ∃! i, ∃ la : z.G.CC, y' = la • y i) ∧ polynomialInSecondVariables p Ch z.G.θ = linProd c y

def AbelRelationGenusZeroAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull →
    (∀ XX, z.Reps XX → (∃ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k ≠ 0) ∧
      ∃ (n : ℕ) (la : Fin n → ℂ_[p]) (μ : Fin n → M.B), ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (la c * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)) ∧
    (z.Level → (∃ y, z.IsVisible₂ y) ∧ ∀ y, z.IsVisible₂ y → Algebra.trdeg ℂ_[p] (Rat p y) = 1 ∧
      (∀ y' : Fin (M.d + 1) → z.G.CC, y' ≠ 0 → Spec p y y' → ∑ j, z.G.θ j * y' j = 0 → z.IsVisible₂ y' ∧ Spec p y' y) ∧
      ∀ XX, z.Reps XX → ∀ u : Rat p y, (u : z.G.CC) ∉ z.G.C' → ∃ f : Fin (M.d + 1) → Rat p y,
        ∀ (φ : Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), y' ≠ 0 →
        (∀ (j k : Fin (M.d + 1)) (r : Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∑ j, z.G.θ j * y' j = 0 → ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (f j) * D k (φ u))

def ChowFormGenusZeroAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull →
    z.Level → ∃ δ Ch, δ < M.R ∧ IsChowAtEveryPrime p z δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChowAtEveryPrime p z δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin (M.d + 1) → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, z.IsVisible₂ y ∧ ∀ y' : Fin (M.d + 1) → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin (M.d + 1) → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y'))

def OldEtaComponentsGrowthBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ c : ℝ, ∀ (z : PtAtEveryPrime M) (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).Cl x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

end

end AbsoluteGrothendieck.L0
