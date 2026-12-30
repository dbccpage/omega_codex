import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroWeightNormAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F)
    (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → NoStableNoncuspidalClass p ρ x →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) → MarkSys p α' β' y →
      AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y → ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ H0) (ρ1 : H1 →* MulAut V),
      IsOpen (H1 : Set (padicInertiaSubgroup p)) → (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h1 σ.2⟩ v) →
      ∀ (w : ℤ) (φ : Fin n' → ℂ_[p] → ℂ_[p]), (∀ e, φ e 1 = 0) →
      (∀ (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ → HasCohomologyWeights p ρ1 ⊤ ψ r ks →
        ∑ e, φ e (ψ ⟨y e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p])) →
      ∀ (e : Fin n') (ν : ℕ) (ζ : ℂ_[p]), 0 < ν → IsPrimitiveRoot ζ (p ^ ν) → ‖φ e ζ‖ = (p : ℝ) ^ ν

structure InCAtEveryPrime : Prop where
  ex : GenusZeroDataExistAtEveryPrime p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPointAtEveryPrime p

structure GaussFieldCocycleHypothesesAtEveryPrime : Prop where
  d : GaussFieldAbelConverse.IntegralGeneratorDifferentBound
  kum : GaussFieldAbelConverse.KummerStatement
  eta : GaussFieldAbelConverse.EtaFormProperties
  nat : GaussFieldAbelConverse.NaturalityStatement
  res : GaussFieldAbelConverse.RestrictionStatement
  ax1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariantsAtEveryPrime
  kex : GaussFieldAbelConverse.OpenFixedFieldExists
  kerDeriv : GaussFieldAbelConverse.DerivationKernelConstants
  h1c : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime
  ext : GaussFieldAbelConverse.ExtensionStatement
  det : DeterminantFactorization.DeterminantStatementAtEveryPrime p
  supp : DeterminantFactorization.CocycleSupportDecompositionAtEveryPrime p
  int : DeterminantFactorization.IntegralWeightSums p
  wc : DeterminantFactorization.SenWeightDeterminationAtEveryPrime p
  gr : DeterminantFactorization.GroupElementLinearTermRules p
  pu : DeterminantFactorization.GroupRingSubstitutionRules p
  pc : DeterminantFactorization.SubstitutionJointContinuity p
  ev : DeterminantFactorization.GroupRingEvaluationRulesAtEveryPrime p
  sw : DeterminantFactorization.SenWeightRulesAtEveryPrime p
  ll : DeterminantFactorization.IntegralLogarithmRulesAtEveryPrime p

def SenTraceEqDetWeightAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ ξ : Fin (d + 1 + e) → ℂ_[p], DeterminantFactorization.Tor p ξ → ∃ (k : ℤ) (H : Subgroup (padicInertiaSubgroup p)) (l : ℂ_[p]),
      MvPowerSeries.constantCoeff (shift p ξ T.trace) = k ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ l ≠ 0 ∧
      ∀ σ ∈ H, DeterminantFactorization.ev p ξ (U σ).det * l = cyclotomicCharPow p σ k * σ • l

def GenusZeroDataExistenceAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull →
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ)
      (x : Fin N → M.B) (φ : Fin N → ℂ_[p] → ℂ_[p]) (hh : ℤ_[p]),
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ CuspClassDecomposition p act U M.T H x φ ∧ hh ≠ 0 ∧
      ∀ (i : Fin N) (ν : ℕ) (a : ℤ_[p]),
        ‖(p : ℂ_[p]) ^ ν * φ i (eps p ν ^ (PadicInt.toZModPow ν a).val) + GaussFieldAbelConverse.zc p (hh * a)‖ ≤ ((p : ℝ) ^ ν)⁻¹
variable {p}
variable (p)

def AbelRelationFormalPartAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (x : Fin N → Fin (d + 1 + e) → ℤ_[p]) (φ : Fin N → ℂ_[p] → ℂ_[p]),
    CuspClassDecomposition p act U T H x φ → ∀ (G : GaussField₂ p (d + 1)) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC), β = beta p G.io G.θ c →
    ∃ gg : Fin (d + 1) → PowerSeries G.CC, IsEulerPrimitiveFamily G (onS G.io β T.trace) gg ∧
      Shape G β x (fun i k => G.θ k * G.io (c k (toV p (x i))) / β (x i)) (onS G.io β T.trace) gg

def EigensectionDeterminantLimitAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (gg : Fin (M.d + 1) → PowerSeries z.G.CC),
    IsEulerPrimitiveFamily z.G z.T.trace gg → (∀ k, Hol z.β (gg k)) → ∀ XX, z.Reps XX →
    ∀ (l : Fin M.h → ℤ_[p]) (ψ : ℕ → AddChar M.B z.G.CC),
    (∀ ν a, ψ ν a = z.G.io (eps p ν) ^ (PadicInt.toZModPow ν (l ⬝ᵥ a)).val) → ∀ k,
    Tendsto (fun ν : ℕ => -((p : z.G.CC) ^ ν * val z.β (ψ ν) (gg k))) atTop
      (𝓝 (z.G.θ k * ∑ i, z.G.zp (l i) * ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k))
variable {p}

def AbPAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Prop :=
  ∃ (N : ℕ) (hh : ℤ_[p]) (μ : Fin N → M.B) (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ hh ≠ 0 ∧
    (∀ c, μ c ≠ 0) ∧ (∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c)) ∧
    ∀ XX, z.Reps XX → (∃ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k ≠ 0) ∧
      ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)
variable (p)

def LevelPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → AbPAtEveryPrime z →
    ∃ (δ : ℕ) (Y : Fin δ → Fin (M.d + 1) → z.G.CC), 0 < δ ∧ δ < M.R ∧ IsGenericHyperplaneSection p z.G.θ Y ∧
      (∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : z.G.CC), y = la • Y i) ∧
      ∀ y, z.IsVisible₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → Rat p y) (v : Rat p y),
        ∀ (φ : Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisible₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v)

end

end AbsoluteGrothendieck.PointsSpecialisationsForms
