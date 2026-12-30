import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.Notation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.ExistenceParts
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CleanPairModule : Prop := ∀ (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
    Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) → Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T lam, IsMod X V d e R b ab D T lam
def Rk_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), 2 ≤ M.R
def Dim_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.MarkedFormHasWeight₂ 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0
def Ad_Cut : Prop := Dim_Cut p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
    (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
      ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

theorem ex_of (h1 : CleanPairModule p) (h3 : Rk_Cut p) (h4 : Dim_Cut p)
    (h5 : Ad_Cut p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : MarkedGroupDataExist₂ p := by
  refine ⟨he, hG, trivial, fun X => ⟨trivial, h1 X, fun M => ⟨h3 X M, ?_, trivial, trivial, h5 h4 X M⟩⟩⟩
  obtain ⟨c, hc1, hc2, -⟩ := h4 X M
  exact ⟨⟨c, hc1, hc2, (hG _).some⟩⟩
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.ExistenceParts
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.FreeCoverPointClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def freeTwistedCoboundarySolution : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∃ x : z.G.CC, ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))

def freeKernelEigensectionExists : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
    (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∀ x : z.G.CC, (∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) → z.RepresentsMarkedClass₂ x

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.FreeCoverPointClasses
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
variable {p : ℕ} [Fact p.Prime]
end

variable (p : ℕ) [Fact p.Prime]

def Fox_Cut : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ β0 : M'.B → z.G.CC, β0 = (fun a => z.β (π a)) →
    Lin z.G.io β0 ∧ (∀ i j, Tate (M'.T i j)) ∧ (∀ y, (∃ a', y = β0 a') ↔ ∃ a, Cong k a 0 ∧ y = z.β a) ∧
    (∃ x w i0, Split p β0 (M'.T.map (onS z.G.io β0)) x w ∧ x i0 = 0 ∧
      dd β0 (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd β0 (fun r => M'.ab (M'.b r)) (w i) = 0) ∧
    IsSublatticeBasisIso k z.β z.T (fun r => M.ab (M.b r)) β0 (M'.T.map (onS z.G.io β0)) fun r => M'.ab (M'.b r)

def Eta_Cut : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M), ∃ c C : ℝ, 0 < c ∧
    ∀ (z' : Pt M') (s : Step z z') (μ : ℝ), 0 < μ → (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) →
    ∀ x' κ, z'.RepresentsMarkedClass₂ x' → z.RepresentsMarkedClass₂ κ → ‖x' - s.φ κ‖ ≤ μ →
      (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta κ i j)‖ ≤ c * μ) ∧
      (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ c * μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

def FoxSublatticeProperty : Prop := MarkedGroupDataExist₂ p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → SenCommutesTwistedEquivariantMap p → Fox_Cut p
def BEta : Prop := EtaExistsUnique p → EtaEmbeddingNaturality p → EtaBoundByIndex p → ClassesOfPoint p → Eta_Cut p
def BU : Prop := MarkedGroupDataExist₂ p → EmbeddingStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → FreeModuleSplittingOnSigma p → SplittingOnTorsionTranslates p → BaseChangeStatement p →
  FunAuxiliaryStatement p → Cmp_Cut p → Tau_Cut p → TranslatesHaveSameClasses p
def BStep : Prop := MarkedGroupDataExist₂ p → FunAuxiliaryStatement p → SplittingProperty p → BaseChangeStatement p → ClassesOfPoint p → Cmp_Cut p → Iso_Cut p →
  Fox_Cut p → Eta_Cut p → StepProperties p

def U_Top : Prop := MarkedGroupDataExist₂ p → EmbeddingStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → FreeModuleSplittingOnSigma p → SplittingOnTorsionTranslates p → BaseChangeStatement p →
  FunAuxiliaryStatement p → IndependenceStatement p → TranslatesHaveSameClasses p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W72
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Data {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) : Prop :=
  Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
    ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam
def del {X : Ctx p} (M : Mod X) : Fin M.R → M.B := fun r => M.ab (M.b r)

def TransportedAction : Prop := ∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1,
    Data p M act c up U → Data p M1 act1 c1 up1 U1 →
    (∀ v ∈ M.V, dZ p (del p M) (M.D v) = th p (M.ab v) - 1) ∧
    (∀ Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h),
      (∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) = Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) →
      Ψ = Ψ') ∧
    ∃ (Φ : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h))
      (U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
      (T' : Matrix (Fin M.R) (Fin M.R) (padicComplexPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)),
      Φ * Φ' = 1 ∧ Φ' * Φ = 1 ∧
      (∀ v ∈ M.V, M1.D (y.φ v) = Φ.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) ∧
      (∀ r, ∑ r1, Φ r1 r * (th p (del p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (del p M r) - 1)) ∧
      ClosedSurfaceClasses.IsFreeSenModule p M.d M.e M.R act c up U' T' ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (del p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (del p M) m)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (del p M) m = 0 → auxiliaryActionDatum p act U' σ m = th p (M.ab (y.u σ)) • auxiliaryActionDatum p act U σ m) ∧
      ∀ t1 u1, isLogHodgeTateDecomposition p M1.d M1.e c1 up1 t1 u1 →
        (Φ.map (iA p)).map (senDerivation₂ p M1.d M1.e c1 t1) + M1.T * Φ.map (iA p) =
          Φ.map (iA p) * T'.map (twistedSubstitutionCp p y.σ (latticeMapMatrix₂ p y.q))

def TransportedActionReduction : Prop := galoisDataGivesSenOperator → SenCommutesTwistedEquivariantMap p → TransportedAction p
def TR_Of : Prop := MarkedGroupDataExist₂ p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SecAuxiliaryStatement p → ClassesOfPoint p → EtaExistsUnique p → EtaEmbeddingNaturality p →
  TransportedAction p → TransportPreservesMultiplicity p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InC : Prop where
  ex : MarkedGroupDataExist₂ p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPoint p

variable {p}
variable (p)

variable {p}
variable (p)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W72.FoxSublattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def foxColumnMatrix₂ {X : Ctx p} (M M' : Mod X) (z : Pt M) {m : ℕ}
    (Ψ2 : Matrix (Fin M.R) (Fin m) (PowerSeries z.G.CC)) :
    Matrix (Fin M.R) (Fin M'.R ⊕ Fin m) (PowerSeries z.G.CC) :=
  fun r t => Sum.elim (fun l => onZ z.G.io z.β (M.D (M'.b l : X.F) r)) (fun j => Ψ2 r j) t

def FoxBasisSublattice : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    ∃ (m n : ℕ) (q : Fin m → Fin M.h → ℤ_[p]) (ξ : Fin n → Fin M.h → ℤ_[p])
      (Ψ2 : Matrix (Fin M.R) (Fin m) (PowerSeries z.G.CC))
      (Θ : Matrix (Fin M'.R ⊕ Fin m) (Fin n × Fin M.R) (PowerSeries z.G.CC))
      (Θ' : Matrix (Fin n × Fin M.R) (Fin M'.R ⊕ Fin m) (PowerSeries z.G.CC)),
      (∀ j, ¬ Cong k (q j) 0) ∧ (∀ j j', Cong k (q j) (q j') → j = j') ∧
      (∀ a, ∃ i, Cong k a (ξ i)) ∧ (∀ i i', Cong k (ξ i) (ξ i') → i = i') ∧
      (∀ r j, Hol z.β (Ψ2 r j)) ∧
      (∀ t u, Hol (fun a => z.β (π a)) (Θ t u) ∧ Hol (fun a => z.β (π a)) (Θ' u t)) ∧
      (∀ (r : Fin M.R) (u : Fin n × Fin M.R), (foxColumnMatrix₂ p M M' z Ψ2 * Θ) r u =
        if r = u.2 then es (z.β (ξ u.1)) else 0) ∧ Θ * Θ' = 1 ∧
      ∀ j, dd z.β (fun r => M.ab (M.b r)) (fun r => Ψ2 r j) = es (z.β (q j)) - 1

def FoxBasisSublatticeOfInputs : Prop := MarkedGroupDataExist₂ p → FunAuxiliaryStatement p → ClassesOfPoint p → FoxBasisSublattice p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W72.FoxSublattice
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W72.FoxSublattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FoxSplittingSublattice : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    ∃ x w i0, Split p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) x w ∧ x i0 = 0 ∧
      dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) (w i) = 0

def FoxSplittingSublatticeOfInputs : Prop := MarkedGroupDataExist₂ p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → SenCommutesTwistedEquivariantMap p → FoxSplittingSublattice p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W72.FoxSublattice
end
