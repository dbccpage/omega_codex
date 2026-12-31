import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Defs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CrossedGroupDataExistAtEveryPrime : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ B : BaseAtEveryPrime p, ClosedSurfaceClasses.L0.HasUniformSymmetricWeightsAtEveryPrime p B → ∃ X : CtxAtEveryPrime p, X.toBaseAtEveryPrime = B ∧ X.P.n = 1) ∧
  ∀ X : CtxAtEveryPrime p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : ModAtEveryPrime X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V.comap X.pr) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p (V.comap X.pr) R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → 
      ∃ D T lam, Up.L0.IsModAtEveryPrime X.P (V.comap X.pr) d e R b (fun y => ab (X.pr y)) D T lam) ∧
    ∀ M : ModAtEveryPrime X, 2 ≤ M.R ∧ Nonempty (PtAtEveryPrime M) ∧ (∀ A : ArithAtEveryPrime X.toBaseAtEveryPrime, M.IsFull → ∃ z : PtAtEveryPrime M, (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A) ∧
      (∀ (M' : ModAtEveryPrime X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : PtAtEveryPrime M, (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ (Pair p X.P.ρ M.up.V act M.up.ab ∧
            IsFoxDerivationMatrix (R := M.FreeModuleRank₂) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U) ∧
          ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.FreeModuleRank₂ act c up U M.T M.δ (M.D '' (Up.L0.Rad X.P.x : Set X.P.F)) M.lam ∧
          (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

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
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + Module.finrank z.G.CC (z.CuspSections₂ x) + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.Cl x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

open Classical in
def CuspStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X),
    (∃ (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V), MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y) ∧
    ∀ (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y →
      2 * g = M.R + 1 ∧ M.FreeModuleRank₂ = M.R + n ∧ n = M.V.index * X.P.n ∧
      SurfSys p M.V g (fun i => ⟨X.pr (α i), (M.hV _).1 (α i).2⟩) (fun i => ⟨X.pr (β i), (M.hV _).1 (β i).2⟩) ∧
      (∀ f, (y f : X.P.F) ∈ Up.L0.Rad X.P.x) ∧
      M.C = Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (y f)) ∧
      LinearIndependent (padicIntMvPowerSeries p M.h) (fun f => M.D (y f)) ∧
      ∀ z : PtAtEveryPrime M, ∃ (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.P.F) (H : Subgroup (padicInertiaSubgroup p))
        (xc : Fin n → z.G.CC) (w : Fin n → Fin M.FreeModuleRank₂ → PowerSeries z.G.CC), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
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
        ∀ x, z.CuspSections₂ x = Submodule.span z.G.CC {v | ∃ f, Eqv z.β (xc f) x ∧ v = es (x - xc f) • w f} ∧
          Module.finrank z.G.CC (z.CuspSections₂ x) = (Finset.univ.filter fun f => Eqv z.β (xc f) x).card ∧
          (∀ v ∈ z.K x, ∀ c : PowerSeries z.G.CC, c ≠ 0 → c • v ∈ z.C → v ∈ z.CuspSections₂ x) ∧
          (∀ k, z.CuspSections₂ x ≤ z.CuspValuedAtTorsionSections k x ∧ z.CuspValuedAtTorsionSections k x ≤ z.CuspValuedAtZeroSections x) ∧
          ∀ v : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC, (∀ r, Hol z.β (v r)) → dd z.β M.δ v = 0 →
            (∃ c : PowerSeries z.G.CC, c ≠ 0 ∧
              c • (ThetaConnection z.T v - (1 + PowerSeries.C x * PowerSeries.X) • v) ∈ z.C) →
            ∃ v0 ∈ z.K x, ∃ c : PowerSeries z.G.CC, c ≠ 0 ∧ c • (v - v0) ∈ z.C

def KernelClassesInvariantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ (y : z.G.CC)
      (K C : Submodule z.G.CC (Fin M'.FreeModuleRank₂ → PowerSeries z.G.CC)),
    K = KK (fun a => z.β (π a)) (M'.up.LineGradedSenMatrix z.G fun a => z.β (π a)) M'.δ y →
    C = (Submodule.span (PowerSeries z.G.CC) ((fun (v : X.P.F) (r : Fin M'.FreeModuleRank₂) =>
      onZ z.G.io (fun a => z.β (π a)) (M'.D v r)) '' (Up.L0.Rad X.P.x : Set X.P.F))).restrictScalars z.G.CC →
    Module.finrank z.G.CC K = Module.finrank z.G.CC (z.K y) ∧
      Module.finrank z.G.CC ↥(K ⊓ C) = Module.finrank z.G.CC (z.CuspSections₂ y)

def StepsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A → ∀ k : ℕ,
    ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = k ∧ M'.IsFull ∧ (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z') A ∧ (M.IsFull → s.Stab M.V)

def TransportPreservesMultiplicityAtEveryPrime : Prop := ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (t : TrAtEveryPrime z z1)
    (x : z.G.CC), z1.m (t.map x) = z.m x ∧ (z.Cl x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k))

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

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
