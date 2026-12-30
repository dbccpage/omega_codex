import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.StableSubspaceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SurfaceWeightOneVector : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
    OnlyWeightsZeroOne p ρ → ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ c : ℝ, ∀ (k : ℕ) (V' S : Subgroup F),
      (∀ v, v ∈ V' ↔ v ∈ V ∧ ∀ l, DeterminantFactorization.AbH p ρ V l → (p : ℤ_[p]) ^ k ∣ l v) → V' ≤ S → S ≤ V →
      ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (Y : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] Ω),
        (∀ φ : ContinuousPadicComplexHoms p V', (φ : V' → ℂ_[p]) ∈ HomsOfWeight₂ p ρ V' 0 → Y φ = 0) →
        (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p V', (∀ u u' : V', (u' : F) = s * u * s⁻¹ →
          (φ' : V' → ℂ_[p]) u = (φ : V' → ℂ_[p]) u') → Y φ' = Y φ) →
        ∀ C : ℝ, (∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), DeterminantFactorization.AbH p ρ V' l →
          (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) → ‖Y φ‖ ≤ C) →
        ∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), DeterminantFactorization.AbH p ρ V l → (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) →
          ‖Y φ‖ ≤ (p : ℝ) ^ (2 * (k : ℝ) + c) * C / (V'.relIndex S : ℝ)

def ConstantTracePrimitivesFree : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T → ∀ w : ℂ_[p],
    (∀ ζ : Fin (d + 1 + e) → ℂ_[p], IsPrimePowerTorsionPoint p ζ → evZ p ζ T.trace = w) →
    ∀ (G : GaussField₂ p (d + 1)) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC), β = beta p G.io G.θ c →
    ∃ gg : Fin (d + 1) → PowerSeries G.CC, PointsSpecialisationsForms.IsEulerPrimitiveFamily G (onS G.io β T.trace) gg ∧ ∀ k, Hol β (gg k) ∧
      ∀ ψ : AddChar (Fin (d + 1 + e) → ℤ_[p]) G.CC, Tors β ψ → val β ψ (gg k) = 0

def TwV {d e R q : ℕ} (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (H : Subgroup (padicInertiaSubgroup p))
    (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (a : Fin q → Fin (d + 1) → ℂ_[p]) : Prop :=
  ∃ y : Fin q → padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p], ∀ i, ∀ σ ∈ H,
    auxiliaryActionDatum p act U σ (W i) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (y i σ)) • W i ∧
      ∀ j, c j (toV p (y i σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a i j - a i j
def IsWeightZeroModTwistedValues {h R q : ℕ} (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (W : Fin q → Fin R → padicIntMvPowerSeries p h)
    (m : Fin R → padicIntMvPowerSeries p h) : Prop :=
  ∀ ζ, IsPrimePowerTorsionPoint p ζ → (T.map (evZ p ζ)).mulVec (fun r => evZ p ζ (iA p (m r))) ∈
    Submodule.span ℂ_[p] (Set.range fun i r => evZ p ζ (iA p (W i r)))
def Inv2 {S : Type} [CommRing S] {R m q : ℕ} (E : Matrix (Fin R) (Fin m) S) (W : Matrix (Fin R) (Fin q) S)
    (La : Matrix (Fin m) (Fin R) S) (La' : Matrix (Fin q) (Fin R) S) (g : S) : Prop :=
  g ≠ 0 ∧ La * E = g • (1 : Matrix (Fin m) (Fin m) S) ∧ La * W = 0 ∧ La' * E = 0 ∧
    La' * W = g • (1 : Matrix (Fin q) (Fin q) S)
def IsFlatModTwistedVectors {d e R m q : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e)))
    (W : Matrix (Fin R) (Fin q) (padicIntMvPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (La' : Matrix (Fin q) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (g : padicIntMvPowerSeries p (d + 1 + e))
    (C : Fin (d + 1) → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (C' : Fin e → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  0 < m ∧ Inv2 E W La La' g ∧ (∀ j r r', Bd p (C j r r')) ∧
  (∀ ΘE, ΘE = (E.map (iA p)).map (senDerivation₂ p d e c t) + T * E.map (iA p) →
    La.map (iA p) * ΘE = ∑ j, t j • C j + ∑ l, u l • C' l ∧
    iA p g • ΘE = E.map (iA p) * (La.map (iA p) * ΘE) + W.map (iA p) * (La'.map (iA p) * ΘE)) ∧
  ∀ j k, iA p g • (C j).map (auxiliaryDerivationDatum p (c k)) - auxiliaryDerivationDatum p (c k) (iA p g) • C j -
    (iA p g • (C k).map (auxiliaryDerivationDatum p (c j)) - auxiliaryDerivationDatum p (c j) (iA p g) • C k) + (C k * C j - C j * C k) = 0

def FlatnessModTwistedVectors : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) (q : ℕ)
      (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (a : Fin q → Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) → TwV p act c U H W a →
    (∀ i, dZ p δ (W i) = 0) → ∀ m0 : Fin R → padicIntMvPowerSeries p (d + 1 + e),
    LinearIndependent (padicIntMvPowerSeries p (d + 1 + e)) (Fin.cons m0 W : Fin (q + 1) → Fin R → padicIntMvPowerSeries p (d + 1 + e)) →
    dZ p δ m0 = 0 → IsWeightZeroModTwistedValues p T W m0 → ∀ t u, isLogHodgeTateDecomposition p d e c up t u →
    ∃ (m : ℕ) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) _)
      (La' : Matrix (Fin q) (Fin R) _) (g : _) (C : _) (C' : _),
      (∀ j, dZ p δ (fun r => E r j) = 0) ∧ IsFlatModTwistedVectors p c T t u E (Matrix.of W).transpose La La' g C C'

def IsSubconnectionModEigensections {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (W : Matrix (Fin R) (Fin q) (PowerSeries CC)) (La : Matrix (Fin m) (Fin R) (PowerSeries CC))
    (La' : Matrix (Fin q) (Fin R) (PowerSeries CC)) (g : PowerSeries CC)
    (Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)) : Prop :=
  Inv2 E W La La' g ∧ Hol β g ∧ (∀ i j, Hol β (E i j)) ∧ (∀ i j, Hol β (La i j)) ∧ (∀ i j, Hol β (La' i j)) ∧
  (∀ i j, Hol β (Γ i j)) ∧ (∀ i, ∃ a : CC, IsEig β T a fun r => W r i) ∧
  ∀ j, g • ThetaConnection T (fun r => E r j) = ((PowerSeries.X : PowerSeries CC) • fun r => (E * Γ) r j) +
    W.mulVec (La'.mulVec (ThetaConnection T fun r => E r j))
def IsEigensectionInSpan {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (W : Matrix (Fin R) (Fin q) (PowerSeries CC)) (La : Matrix (Fin m) (Fin R) (PowerSeries CC))
    (La' : Matrix (Fin q) (Fin R) (PowerSeries CC)) (g : PowerSeries CC) (x : CC)
    (v : Fin R → PowerSeries CC) : Prop :=
  IsEig β T x v ∧ g • v = E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v)

def SurfaceGroupEigensections : Prop := ∀ (g0 h R m q : ℕ) (G : GaussField₂ p g0) (β : (Fin h → ℤ_[p]) → G.CC) T xs ws E W La La' g Γ,
    (∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) → EigBasis p (R := R) β T xs ws → 0 < m →
    IsSubconnectionModEigensections p (m := m) (q := q) β T E W La La' g Γ → ∃ x v, La.mulVec v ≠ 0 ∧ IsEigensectionInSpan p β T E W La La' g x v

def MinorLogDerivIndependent : Prop := ∀ (g0 h R m q : ℕ) (G : GaussField₂ p g0) (β : (Fin h → ℤ_[p]) → G.CC) T xs ws E W La La' g Γ,
    (∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) → (∀ a, β a ∈ G.FF) → EigBasis p (R := R) β T xs ws →
    IsSubconnectionModEigensections p (m := m) (q := q) β T E W La La' g Γ → (∀ i j n, PowerSeries.coeff n (T i j) ∈ G.FF) →
    (∀ i j n, PowerSeries.coeff n (E i j) ∈ G.FF) → (∀ i j n, PowerSeries.coeff n (W i j) ∈ G.FF) →
    (∀ i j n, PowerSeries.coeff n (La i j) ∈ G.FF) → (∀ i j n, PowerSeries.coeff n (La' i j) ∈ G.FF) →
    (∀ i j n, PowerSeries.coeff n (Γ i j) ∈ G.FF) → (∀ n, PowerSeries.coeff n g ∈ G.FF) →
    ∀ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin g0 → G.CC → G.CC) (x : G.CC), isLogDerivations (G.ext hL) D → (∀ σ : isometricAutFixing L, Eqv β x (σ.1 x)) →
      (∃ v, La.mulVec v ≠ 0 ∧ IsEigensectionInSpan p β T E W La La' g x v) → ∃ μ : ℕ, 0 < μ ∧
      ∀ (k : Fin g0) (C : Matrix (Fin m) (Fin m) (PowerSeries G.CC)), (∀ i j, Hol β (C i j)) →
        (∃ g', Hol β g' ∧ CoefficientwiseDerivation₂ (D k) g = PowerSeries.X * g') →
        g • Γ.map (CoefficientwiseDerivation₂ (D k)) - CoefficientwiseDerivation₂ (D k) g • Γ + (PowerSeries.X : PowerSeries G.CC) • (C * Γ - Γ * C) -
          (g • ((PowerSeries.X : PowerSeries G.CC) • C).map (PowerSeries.derivative (R := G.CC)) -
            (PowerSeries.derivative (R := G.CC) g * PowerSeries.X) • C) = 0 →
        ∃ γ : G.CC, ∀ (ψ : AddChar (Fin h → ℤ_[p]) G.CC) (n : ℕ), Tors β ψ → (∀ a, ψ a ^ p ^ n = 1) →
          val β ψ g ≠ 0 → ∃ a : G.CC, a ≠ 0 ∧ a ^ p ^ n ∈ L ∧
            (∀ (σ : isometricAutFixing L) b, σ.1 x = x + β b → σ.1 a = ψ b ^ μ * a) ∧
            D k (a ^ p ^ n) = (p : G.CC) ^ n * γ * a ^ p ^ n

def WeightZeroCycleConstantClassFree : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) (q : ℕ)
      (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (a : Fin q → Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) → TwV p act c U H W a →
    (∀ i, dZ p δ (W i) = 0) → ∀ m0 : Fin R → padicIntMvPowerSeries p (d + 1 + e),
    LinearIndependent (padicIntMvPowerSeries p (d + 1 + e)) (Fin.cons m0 W : Fin (q + 1) → Fin R → padicIntMvPowerSeries p (d + 1 + e)) →
    dZ p δ m0 = 0 → IsWeightZeroModTwistedValues p T W m0 →
    ∀ (G : GaussField₂ p (d + 1)) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC), β = beta p G.io G.θ c → Function.Injective β →
    (∀ x, KK β (T.map (onS G.io β)) δ x ≠ ⊥ → G.IsContinuousHomOnOpenSubgroup (G.PP β x) ∧
      ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC), GaussFieldAbelConverse.GenOver G.FF L x0 F ∧
        ∀ σ : G.De, (∀ a ∈ L, σ.1 a = a) → Eqv β x (σ.1 x)) →
    ∃ x, ∃ v ∈ KK β (T.map (onS G.io β)) δ x, G.hy (G.PP β x) = 0 ∧
      ∀ (g : PowerSeries G.CC) (f : Fin q → PowerSeries G.CC),
        g • v = ∑ i, f i • (fun r => onZ G.io β (W i r)) → g = 0

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
