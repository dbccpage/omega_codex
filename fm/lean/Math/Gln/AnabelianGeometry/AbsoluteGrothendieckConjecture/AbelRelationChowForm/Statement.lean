import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroWeightNorm : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F)
    (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → NoStableNoncuspidalClass p ρ x →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) → MarkSys p α' β' y →
      AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y → ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ H0) (ρ1 : H1 →* MulAut V),
      IsOpen (H1 : Set (padicInertiaSubgroup p)) → (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h1 σ.2⟩ v) →
      ∀ (w : ℤ) (φ : Fin n' → ℂ_[p] → ℂ_[p]), (∀ e, φ e 1 = 0) →
      (∀ (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ → HasCohomologyWeights p ρ1 ⊤ ψ r ks →
        ∑ e, φ e (ψ ⟨y e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p])) →
      ∀ (e : Fin n') (ν : ℕ) (ζ : ℂ_[p]), 0 < ν → IsPrimitiveRoot ζ (p ^ ν) → ‖φ e ζ‖ = (p : ℝ) ^ ν

structure InC : Prop where
  ex : GenusZeroDataExist p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPoint p

structure GaussFieldCocycleHypotheses : Prop where
  d : GaussFieldAbelConverse.IntegralGeneratorDifferentBound
  kum : GaussFieldAbelConverse.KummerStatement
  eta : GaussFieldAbelConverse.EtaFormProperties
  nat : GaussFieldAbelConverse.NaturalityStatement
  res : GaussFieldAbelConverse.RestrictionStatement
  ax1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants
  kex : GaussFieldAbelConverse.OpenFixedFieldExists
  kerDeriv : GaussFieldAbelConverse.DerivationKernelConstants
  h1c : GaussFieldAbelConverse.TateTwistH1VanishingCp
  ext : GaussFieldAbelConverse.ExtensionStatement
  det : DeterminantFactorization.DeterminantStatement p
  supp : DeterminantFactorization.CocycleSupportDecomposition p
  int : DeterminantFactorization.IntegralWeightSums p
  wc : DeterminantFactorization.WeightDetermination p
  gr : DeterminantFactorization.GroupElementLinearTermRules p
  pu : DeterminantFactorization.GroupRingSubstitutionRules p
  pc : DeterminantFactorization.SubstitutionJointContinuity p
  ev : DeterminantFactorization.GroupRingEvaluationRules p
  sw : DeterminantFactorization.SenWeightRules p
  ll : DeterminantFactorization.IntegralLogarithmRules p

def SenTraceEqDetWeight : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ ξ : Fin (d + 1 + e) → ℂ_[p], DeterminantFactorization.Tor p ξ → ∃ (k : ℤ) (H : Subgroup (padicInertiaSubgroup p)) (l : ℂ_[p]),
      MvPowerSeries.constantCoeff (shift p ξ T.trace) = k ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ l ≠ 0 ∧
      ∀ σ ∈ H, DeterminantFactorization.ev p ξ (U σ).det * l = cyclotomicCharPow p σ k * σ • l

def CuspClassDecomposition {h R N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (H : Subgroup (padicInertiaSubgroup p)) (x : Fin N → Fin h → ℤ_[p])
    (φ : Fin N → ℂ_[p] → ℂ_[p]) : Prop :=
  3 ≤ N ∧ ∑ i, x i = 0 ∧
  (∃ m : ℕ, ∀ t : Fin N → ℤ_[p], ∑ i, t i = 0 → ∃ l : Fin h → ℤ_[p], ∀ i, l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t i) ∧
  (∀ i, φ i 1 = 0) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
  (∀ σ ∈ H, ∀ i, act σ (toV p (x i)) = toV p (inertiaCyclotomicCharVal p σ • x i)) ∧
  ∃ (w : ℤ) (c ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (μ : padicIntMvPowerSeries p h) (νc : Fin N → padicInertiaSubgroup p → padicIntMvPowerSeries p 1),
    (∀ i, DeterminantFactorization.IsAugmentationAddCocycle p H (DeterminantFactorization.tw p 1) (νc i)) ∧
    (∀ σ ∈ H, (U σ).det = MvPowerSeries.C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * c σ ∧
      MvPowerSeries.constantCoeff (c σ) = 1 ∧ DeterminantFactorization.IsIntegralLogarithm p (c σ) (ν σ) ∧
      ν σ = ∑ i, DeterminantFactorization.push p ![x i] (νc i σ) + (openActionSubst p act σ μ - μ)) ∧
    ∀ ξ : Fin h → ℂ_[p], DeterminantFactorization.Tor p ξ →
      MvPowerSeries.constantCoeff (shift p ξ T.trace) = w + ∑ i, φ i (DeterminantFactorization.ev p ξ (DeterminantFactorization.grp p (x i)))

def GenusZeroDataExistence : Prop := ∀ X : Ctx p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull →
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ)
      (x : Fin N → M.B) (φ : Fin N → ℂ_[p] → ℂ_[p]) (hh : ℤ_[p]),
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ CuspClassDecomposition p act U M.T H x φ ∧ hh ≠ 0 ∧
      ∀ (i : Fin N) (ν : ℕ) (a : ℤ_[p]),
        ‖(p : ℂ_[p]) ^ ν * φ i (eps p ν ^ (PadicInt.toZModPow ν a).val) + GaussFieldAbelConverse.zc p (hh * a)‖ ≤ ((p : ℝ) ^ ν)⁻¹

variable {p}
def IsEulerPrimitiveFamily {g : ℕ} (G : GaussField₂ p g) (aa : PowerSeries G.CC) (gg : Fin g → PowerSeries G.CC) : Prop :=
  (∀ n, PowerSeries.coeff n aa ∈ G.FF) ∧ (∀ k, PowerSeries.constantCoeff (gg k) = 0) ∧
  ∀ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (D : Fin g → G.CC → G.CC), isLogDerivations (G.ext hL) D → ∀ (k : Fin g) (n : ℕ),
      D k (PowerSeries.coeff n aa) = (n : G.CC) * PowerSeries.coeff n (gg k)
def auxiliaryForm {CC : Type} [Field CC] (q : ℕ) (f : PowerSeries CC) : PowerSeries CC :=
  f - PowerSeries.C (q : CC)⁻¹ * PowerSeries.rescale (q : CC) f
def Shape {g h N : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (x : Fin N → Fin h → ℤ_[p])
    (ρ : Fin N → Fin g → G.CC) (aa : PowerSeries G.CC) (gg : Fin g → PowerSeries G.CC) : Prop :=
  ∃ (A : Fin N → PowerSeries G.CC) (w0 : G.CC) (m0 : PowerSeries G.CC) (mm : Fin g → PowerSeries G.CC),
    (∀ i, PowerSeries.constantCoeff (A i) = 0) ∧ Hol β m0 ∧ (∀ k, Hol β (mm k)) ∧
    auxiliaryForm p aa = PowerSeries.C w0 + PowerSeries.X * m0 + ∑ i, A i ∧
    (∀ k, auxiliaryForm p (gg k) = PowerSeries.X * mm k + ∑ i, PowerSeries.C (ρ i k) * A i) ∧
    ∀ i, ∃ (j : Fin h) (x' : Fin h → ℤ_[p]), x i = x i j • x' ∧
      Hol (fun a : Fin h → ℤ_[p] => β (a j • x'))
        (PowerSeries.derivative (R := G.CC) (PowerSeries.derivative (R := G.CC) (A i)))
variable (p)

def AbelRelationFormalPart : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (x : Fin N → Fin (d + 1 + e) → ℤ_[p]) (φ : Fin N → ℂ_[p] → ℂ_[p]),
    CuspClassDecomposition p act U T H x φ → ∀ (G : GaussField₂ p (d + 1)) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC), β = beta p G.io G.θ c →
    ∃ gg : Fin (d + 1) → PowerSeries G.CC, IsEulerPrimitiveFamily G (onS G.io β T.trace) gg ∧
      Shape G β x (fun i k => G.θ k * G.io (c k (toV p (x i))) / β (x i)) (onS G.io β T.trace) gg

def HolomorphicTorsionValues : Prop := ∀ (g h N : ℕ) (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (x : Fin N → Fin h → ℤ_[p])
    (ρ : Fin N → Fin g → G.CC) (aa : PowerSeries G.CC) (gg : Fin g → PowerSeries G.CC) (φ : Fin N → G.CC → G.CC)
    (w : G.CC), (∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) → (∀ a, β a = 0 → a = 0) →
    3 ≤ N → (∃ m : ℕ, ∀ t : Fin N → ℤ_[p], ∑ i, t i = 0 →
      ∃ l : Fin h → ℤ_[p], ∀ i, l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t i) → ∑ i, x i = 0 → (∀ i, φ i 1 = 0) →
    Hol β aa → (∀ ψ : AddChar (Fin h → ℤ_[p]) G.CC, Tors β ψ → val β ψ aa = w + ∑ i, φ i (ψ (x i))) →
    (∀ k, PowerSeries.constantCoeff (gg k) = 0) → Shape G β x ρ aa gg →
    ∀ k, Hol β (gg k) ∧ ∀ ψ : AddChar (Fin h → ℤ_[p]) G.CC, Tors β ψ →
      val β ψ (gg k) = ∑ i, φ i (ψ (x i)) * ρ i k

def EigensectionDeterminantLimit : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (gg : Fin (M.d + 1) → PowerSeries z.G.CC),
    IsEulerPrimitiveFamily z.G z.T.trace gg → (∀ k, Hol z.β (gg k)) → ∀ XX, z.Reps XX →
    ∀ (l : Fin M.h → ℤ_[p]) (ψ : ℕ → AddChar M.B z.G.CC),
    (∀ ν a, ψ ν a = z.G.io (eps p ν) ^ (PadicInt.toZModPow ν (l ⬝ᵥ a)).val) → ∀ k,
    Tendsto (fun ν : ℕ => -((p : z.G.CC) ^ ν * val z.β (ψ ν) (gg k))) atTop
      (𝓝 (z.G.θ k * ∑ i, z.G.zp (l i) * ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k))

variable {p}
def AbP {X : Ctx p} {M : Mod X} (z : Pt M) : Prop :=
  ∃ (N : ℕ) (hh : ℤ_[p]) (μ : Fin N → M.B) (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ hh ≠ 0 ∧
    (∀ c, μ c ≠ 0) ∧ (∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c)) ∧
    ∀ XX, z.Reps XX → (∃ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k ≠ 0) ∧
      ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (GaussFieldAbelConverse.zc p hh * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)
variable (p)

def IsGenericHyperplaneSection {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n δ : ℕ} (θ : Fin n → Ω) (y : Fin δ → Fin n → Ω) : Prop :=
  AlgebraicIndependent ℂ_[p] θ ∧
  (∀ i, y i ≠ 0 ∧ ∑ j, θ j * y i j = 0 ∧ Algebra.trdeg ℂ_[p] (Rat p (y i)) = 1) ∧
  (∀ (i i' : Fin δ) (la : Ω), y i = la • y i' → i = i') ∧
  ∃ (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c : Ω), c ≠ 0 ∧ polynomialInSecondVariables p Ch θ = linProd c y

def LevelProperties : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → AbP z →
    ∃ (δ : ℕ) (Y : Fin δ → Fin (M.d + 1) → z.G.CC), 0 < δ ∧ δ < M.R ∧ IsGenericHyperplaneSection p z.G.θ Y ∧
      (∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : z.G.CC), y = la • Y i) ∧
      ∀ y, z.IsVisible₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → Rat p y) (v : Rat p y),
        ∀ (φ : Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisible₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v)

def IsChowForm {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (θ : Fin n → Ω) (V : (Fin n → Ω) → Prop) (δ : ℕ)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) ∧
  (∀ f : MvPolynomial (Fin n) ℂ_[p], MvPolynomial.rename Sum.inl f ∣ Ch → IsUnit f) ∧
  ∃ (c : Ω) (y : Fin δ → Fin n → Ω), c ≠ 0 ∧ (∀ i, V (y i)) ∧
    (∀ y', V y' → ∃! i, ∃ la : Ω, y' = la • y i) ∧ polynomialInSecondVariables p Ch θ = linProd c y

def CurveSpecialisationProperties : Prop := ∀ (CC : Type) [Field CC] [Algebra ℂ_[p] CC] (n : ℕ) (y : Fin n → CC), y ≠ 0 →
    Algebra.trdeg ℂ_[p] (Rat p y) = 1 →
    (∀ (θ : Fin n → CC) (G : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]), AlgebraicIndependent ℂ_[p] θ →
      ∑ j, θ j * y j = 0 →
      (∀ w : Fin n → CC, ∑ j, w j * y j = 0 → MvPolynomial.aeval (Sum.elim θ w) G = 0) →
      ∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y' t w : Fin n → Ω), y' ≠ 0 → Spec p y y' →
        ∑ j, t j * y' j = 0 → ∑ j, w j * y' j = 0 → MvPolynomial.aeval (Sum.elim t w) G = 0) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y' : Fin n → Ω), Spec p y y' →
      Algebra.trdeg ℂ_[p] (Rat p y') = 1 → Spec p y' y) ∧
    ∀ τ : Fin n → ℂ_[p], ∑ j, algebraMap ℂ_[p] CC (τ j) * y j ≠ 0 → ∃ S : Finset (Fin n → ℂ_[p]),
      ∀ y' : Fin n → ℂ_[p], Spec p y y' → ∑ j, τ j * y' j = 0 → ∃ q ∈ S, ∃ la : ℂ_[p], y' = la • q

def LinearProductSpecializes : Prop := ∀ (CC : Type) [Field CC] [Algebra ℂ_[p] CC] (n δ : ℕ) (θ : Fin n → CC) (c : CC)
    (y : Fin δ → Fin n → CC) (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]), AlgebraicIndependent ℂ_[p] θ →
    (∀ i, y i ≠ 0 ∧ ∑ j, θ j * y i j = 0) → polynomialInSecondVariables p Ch θ = linProd c y →
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin n → Ω),
      ∃ (c' : Ω) (y' : Fin δ → Fin n → Ω), polynomialInSecondVariables p Ch t = linProd c' y' ∧
        ∀ i, y' i ≠ 0 ∧ Spec p (y i) (y' i) ∧ ∑ j, t j * y' i j = 0

def ChowFormExistence : Prop := ∀ (CC : Type) [Field CC] [IsAlgClosed CC] [Algebra ℂ_[p] CC] (n δ : ℕ) (θ : Fin n → CC)
    (Y : Fin δ → Fin n → CC) (V : (Fin n → CC) → Prop), IsGenericHyperplaneSection p θ Y →
    (∀ y, V y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : CC), y = la • Y i) →
    (∀ y, V y → Algebra.trdeg ℂ_[p] (Rat p y) = 1 ∧
      ∀ y' : Fin n → CC, y' ≠ 0 → Spec p y y' → ∑ j, θ j * y' j = 0 → V y' ∧ Spec p y' y) ∧
    ∃ Ch, IsChowForm p θ V δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChowForm p θ V δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin n → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, V y ∧ ∀ y' : Fin n → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin n → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin n → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, V y0 ∧ Spec p y0 y'))

def ImplicitDifferentialTrdegOne : Prop := ∀ (CC : Type) [Field CC] [Algebra ℂ_[p] CC] (E : IntermediateField ℂ_[p] CC),
    Algebra.trdeg ℂ_[p] E = 1 → ∀ u v : E, (∀ a : ℂ_[p], algebraMap ℂ_[p] CC a ≠ u) → ∃ q : E,
    ∀ (φ : E →ₐ[ℂ_[p]] CC) (L : Subfield CC) (D : CC → CC), (∀ r, φ r ∈ L) →
      (∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b) → (∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) →
      (∀ a : ℂ_[p], D (algebraMap ℂ_[p] CC a) = 0) → D (φ v) = φ q * D (φ u)

def DerivationBoundAlgebraicExt : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (K L : Subfield CC) (D : CC → CC) (Λ : ℝ), ‖(p : CC)‖ = (p : ℝ)⁻¹ → K ≤ L →
    IsClosed (K : Set CC) → closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ → (∀ z ∈ L, isAlgebraicOverSubfield K z) →
    (∀ a ∈ L, D a ∈ L) → (∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b) →
    (∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) → 0 < Λ →
    (∀ a ∈ K, ∀ n : ℕ, ‖D^[n] a‖ ≤ Λ ^ n * ‖a‖) → (∀ z ∈ L, ∃ C : ℝ, ∀ n : ℕ, ‖D^[n] z‖ ≤ C * Λ ^ n) →
    ∀ z ∈ L, ‖D z‖ ≤ (p : ℝ) ^ 2 * Λ * ‖z‖

def DerivationAgreementNormBound : Prop := ∀ (g : ℕ) (G : GaussField₂ p g) (L L' : Subfield G.CC) (x0 x0' : G.CC) (F F' : Polynomial G.CC)
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (hL' : GaussFieldAbelConverse.GenOver G.FF L' x0' F') (D D' : Fin g → G.CC → G.CC),
    isLogDerivations (G.ext hL) D → isLogDerivations (G.ext hL') D' →
    (∀ k, ∀ a ∈ L, a ∈ L' → D k a = D' k a) ∧ ∀ k, ∀ a ∈ G.FF, D k a ∈ G.FF ∧ ‖D k a‖ ≤ ‖a‖

end
end AbsoluteGrothendieck.PointsSpecialisationsForms
