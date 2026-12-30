import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveHodgeTateWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenMatrixExistsAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U, openActionHodgeTateData p d e act c up → IsContinuousMatrixCocycle p act U →
    ∃ T, IsSenMatrixModule p d e R act c up U T

def SenMatrixIsDerivativeOnFibreAtOneAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, IsSenMatrixModule p d e R act c up U T →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      isContinuousPadicRep p H (fun σ => (U σ).map MvPowerSeries.constantCoeff) ∧
      isSenDerivMatrix p H (repMatrixComplexPadic p fun σ => (U σ).map MvPowerSeries.constantCoeff)
        fun i j => MvPowerSeries.constantCoeff (T i j)

def CharacterVectorIsSenEigenvectorAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, IsSenMatrixModule p d e R act c up U T →
    ∀ (G : GaussField₂ p (d + 1)) (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U), A.io = G.io → GaussFieldAbelConverse.IsRes A res →
    ∀ (V : Subgroup (padicInertiaSubgroup p)) (n : Fin R → PowerSeries G.CC) (w : ℤ), IsOpen (V : Set (padicInertiaSubgroup p)) →
    (∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → ∀ r,
      ∑ l, onZ G.io (beta p G.io G.θ c) (U (res σ) r l) *
        PowerSeries.rescale (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)))
          (PowerSeries.map (σ.1 : G.CC →+* G.CC) (n l)) =
        PowerSeries.C (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w) * n r) →
    ∀ r, ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n r = (w : PowerSeries G.CC) * n r
variable {p}

structure WeightOneQuotientModuleAtEveryPrime (X : R.CtxAtEveryPrime p) where
  V : Subgroup X.F
  d : ℕ
  R : ℕ
  b : Fin R → V
  act : OpenInertiaAction p (d + 1 + 0)
  ab : X.F → Fin (d + 1 + 0) → ℤ_[p]
  c : Fin (d + 1) → (padicRationalSpace p (d + 1 + 0) →+ ℂ_[p])
  D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + 0)
  U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + 0))
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + 0))
  V_open : IsOpen (V : Set X.F)
  free : IsFreeProPBasis p V R b
  pair : Pair p X.ρ V act ab
  isFoxDerivationMatrix₄ : IsFoxDerivationMatrix (R := R) (m := 0) p X.ρ V V act ab b Fin.elim0 D U
  bare : IsSenMatrixModule p d 0 R act c Fin.elim0 U T

namespace WeightOneQuotientModuleAtEveryPrime
open AbsoluteGrothendieck.CurveHodgeTateWeights.WeightOneQuotientModule
variable {X : R.CtxAtEveryPrime p} (M : WeightOneQuotientModuleAtEveryPrime X) (G : GaussField₂ p (M.d + 1))

def β : (Fin (M.d + 1 + 0) → ℤ_[p]) → G.CC := beta p G.io G.θ M.c

def RestrictedSenMatrix : Matrix (Fin M.R) (Fin M.R) (PowerSeries G.CC) := M.T.map (onS G.io (M.β G))

def δ : Fin M.R → Fin (M.d + 1 + 0) → ℤ_[p] := fun r => M.ab (M.b r)

def Sec (q : G.De → X.F) (k : Fin (M.d + 1)) (x : G.CC) (w : Fin M.R → PowerSeries G.CC) : Prop :=
  IsEig (M.β G) (M.RestrictedSenMatrix G) x w ∧ dd (M.β G) M.δ w = 0 ∧
  (G.HoldsOnOpenGaussSubgroup fun σ => σ.1 x - x = - M.β G (M.ab (q σ))) ∧
  ∀ l : X.F → ℤ_[p], IsHom p M.V l →
    ∑ r, PowerSeries.constantCoeff (w r) * G.zp (l (M.b r)) = G.hy (fun σ => ![l (q σ)]) 0 k * G.θ k

end WeightOneQuotientModuleAtEveryPrime

def HodgeTateWeightsLeOneAtEveryPrime {X : R.CtxAtEveryPrime p} (V : Subgroup X.F) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧ actionPreservesSubgroup p X.ρ H V ∧
    ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → V → ℂ_[p]) (k : Fin n → ℤ),
      (∀ i, k i ≤ 1 ∧ isCyclotomicEigenHom p X.ρ V H (k i) (ψ i)) ∧ φ = fun u => ∑ i, c i * ψ i u
variable (p)

def SectionGivesEigensectionsAtEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (M : WeightOneQuotientModuleAtEveryPrime X) (G : GaussField₂ p (M.d + 1)) (L : Subfield G.CC) (x0 : G.CC)
    (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut G.CC → X.F), A.io = G.io → GaussFieldAbelConverse.IsRes A res → A.U ≤ M.act.G →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    (∀ k, ∑ i, M.β G (Pi.single i 1) * G.hy (fun δ => M.ab (cc δ.1)) i k = 0) →
    ∃ x : G.CC, ∀ k, ∃ w, M.Sec G (fun δ => cc δ.1) k x w

def End_Cut_atEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (M : WeightOneQuotientModuleAtEveryPrime X) (G : GaussField₂ p (M.d + 1)) (J : ℕ), 1 ≤ M.d →
    (∀ a : Fin M.R → G.CC, ∑ i, a i * M.β G (M.δ i) = 0 →
      (Polynomial.aeval ((M.RestrictedSenMatrix G).map PowerSeries.constantCoeff) (IntegerWeightPolynomial G.CC J)) *ᵥ a = 0) → HodgeTateWeightsLeOneAtEveryPrime M.V
variable {p}

structure CvAtEveryPrime {X : R.CtxAtEveryPrime p} (A : R.ArithAtEveryPrime X) where
  T : R.PreAtEveryPrime A
  full : T.E = ⊤
  V : Subgroup X.F
  V_open : IsOpen (V : Set X.F)
  R : ℕ
  b : Fin R → V
  free : IsFreeProPBasis p V R b
  d : ℕ
  d1 : 1 ≤ d
  a : Fin (d + 1) → Qb p
  inj : Function.Injective a
  kum : ∀ j, ∃ r : ℕ → T.KK, r 0 = T.x - algebraMap (Qb p) T.KK (a j) ∧ ∀ k, r (k + 1) ^ p = r k
  unr : ∀ O : Place (Qb p) T.KK, O.1.valuation (T.x - algebraMap (Qb p) T.KK (a 0)) < 1 →
    T.Par V O (T.x - algebraMap (Qb p) T.KK (a 0))
  chars : ∀ O0 : Place (Qb p) T.KK, O0.1.valuation (T.x - algebraMap (Qb p) T.KK (a 0)) < 1 →
    ∃ l : X.F → ℤ_[p], IsHom p V l ∧ ∀ (O : Place (Qb p) T.KK) (ν : X.F),
      O.1.valuation (T.x - algebraMap (Qb p) T.KK (a 0)) < 1 → T.Gen V O ν → (l ν ≠ 0 ↔ ∃ v ∈ V, T.MapsPlaceTo₄ v O O0)

namespace CvAtEveryPrime
open AbsoluteGrothendieck.CurveHodgeTateWeights.Cv
variable {X : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime X} (C : CvAtEveryPrime A)

def N : ℕ := Module.finrank (RatFunc (Qb p)) (C.T.M C.V)

def IsEmbeddingCocycleNearOne {n : ℕ} (G : GaussField₂ p n) (io : C.T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ C.T.D ⊓ C.V ∧ ∀ z, σ.1 (io z) = io (C.T.a (q σ) z)

def IsLogFormKummerFamily (κ : X.F → Fin (C.d + 1) → ℤ_[p]) : Prop :=
  (∀ j, IsHom p ⊤ fun v => κ v j) ∧
  (∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v,
    κ (X.ρ σ v) = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) • κ v) ∧
  ∀ j, CrossedProductTowers.LogFormPullbackAt p C.T.x C.T.a (C.T.D ⊓ C.V : Subgroup X.F) ![1] (fun v => ![κ v j]) ![1]
    ![(C.T.x - algebraMap (Qb p) C.T.KK (C.a j))⁻¹]

end CvAtEveryPrime
variable (p)

def Kum_Cut_atEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (A : R.ArithAtEveryPrime X) (C : CvAtEveryPrime A), ∃ κ, C.IsLogFormKummerFamily κ

def Lat_Cut_atEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (A : R.ArithAtEveryPrime X) (C : CvAtEveryPrime A) (κ : X.F → Fin (C.d + 1) → ℤ_[p]), C.IsLogFormKummerFamily κ →
    ∃ (act : OpenInertiaAction p (C.d + 1 + 0)) (ab : X.F → Fin (C.d + 1 + 0) → ℤ_[p])
      (c : Fin (C.d + 1) → (padicRationalSpace p (C.d + 1 + 0) →+ ℂ_[p])),
      Pair p X.ρ C.V act ab ∧ openActionHodgeTateData p C.d 0 act c Fin.elim0 ∧
      ∀ v ∈ C.V, ∀ j, c j (toV p (ab v)) = GaussFieldAbelConverse.zc p (κ v j)

def Sct_Cut_atEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (A : R.ArithAtEveryPrime X) (C : CvAtEveryPrime A) (n : ℕ) (G : GaussField₂ p n) (io : C.T.KK →+* G.CC)
    (U0 : Subgroup (padicInertiaSubgroup p)), IsOpen (U0 : Set (padicInertiaSubgroup p)) → OvQ G io →
    isAlgebraicOverSubfield (Subfield.closure (Set.range (fun s : Qb p => G.io (algebraMap (Qb p) ℂ_[p] s)) ∪ Set.range G.θ))
      (io C.T.x) →
    ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (B : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL))
      (res : isometricAutFixing B.H →* B.U) (cc : RingAut G.CC → X.F), B.io = G.io ∧ GaussFieldAbelConverse.IsRes B res ∧ B.U ≤ U0 ∧
      (∀ σ : isometricAutFixing B.H, cc σ.1 ∈ C.V) ∧
      (∀ (σ τ : isometricAutFixing B.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) ∧
      (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
        factorsThroughFiniteQuotient B.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) ∧ C.IsEmbeddingCocycleNearOne G io fun δ => cc δ.1

def Pts_Cut_atEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (A : R.ArithAtEveryPrime X) (C : CvAtEveryPrime A) (G : GaussField₂ p (C.d + 1)),
    ∃ io : Fin (C.N * C.d) → (C.T.KK →+* G.CC), (∀ i, OvQ G (io i) ∧ io i C.T.x ∉ G.C' ∧
      isAlgebraicOverSubfield (Subfield.closure (Set.range (fun s : Qb p => G.io (algebraMap (Qb p) ℂ_[p] s)) ∪ Set.range G.θ))
        (io i C.T.x) ∧
      ∑ j, G.θ j * (io i C.T.x - G.io (algebraMap (Qb p) ℂ_[p] (C.a j)))⁻¹ = 0) ∧
    ∀ i i', (∀ z ∈ C.T.M C.V, io i z = io i' z) → i = i'

def Sep_Cut_atEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (A : R.ArithAtEveryPrime X) (C : CvAtEveryPrime A)
    [FiniteDimensional (RatFunc (Qb p)) (C.T.M C.V)] (n : ℕ) (G : GaussField₂ p n) (ι : Type) [Fintype ι]
    (io : ι → (C.T.KK →+* G.CC)) (y : G.CC) (m : ℕ) (g : Fin m → C.T.M C.V) (c : ι → G.CC),
    y ∉ G.C' → (∀ i, OvQ G (io i) ∧ io i C.T.x = y) → (∀ i i', (∀ z ∈ C.T.M C.V, io i z = io i' z) → i = i') →
    (∀ (k : Fin m) (b : Place (Qb p) (C.T.M C.V)), -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g k)) →
    (∀ l : X.F → ℤ_[p], IsHom p C.V l → ∃ a : Fin m → ℂ_[p],
      (∀ (b : Place (Qb p) (C.T.M C.V)) (O : Place (Qb p) C.T.KK) (ν : X.F),
        O.1.comap (algebraMap (C.T.M C.V) C.T.KK) = b.1 → C.T.Gen C.V O ν →
        ∑ k, a k * algebraMap (Qb p) ℂ_[p] (placeResidue b (g k)) = GaussFieldAbelConverse.zc p (l ν)) ∧
      ∑ i, c i * ∑ k, G.io (a k) * io i (g k) = 0) → c = 0

def CoreStatement₂AtEveryPrime : Prop := ∀ (X : R.CtxAtEveryPrime p) (A : R.ArithAtEveryPrime X) (C : CvAtEveryPrime A),
    C.N * C.d + 1 ≤ C.R ∧ (C.N * C.d + 1 = C.R → HodgeTateWeightsLeOneAtEveryPrime C.V)

def CoreImpliesCurveStatementAtEveryPrime : Prop := CoreStatement₂AtEveryPrime p → CurveSurfaceGroup.EigensectionCountBoundAtEveryPrime p

end

end AbsoluteGrothendieck.CurveHodgeTateWeights
