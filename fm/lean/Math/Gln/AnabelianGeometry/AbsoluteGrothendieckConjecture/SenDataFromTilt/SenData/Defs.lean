import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.SenOperatorTilt.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenDataFromTilt.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter
  Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev inertiaCyclotomicCharVal (σ : padicInertiaSubgroup p) : ℤ_[p] := ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])

def senCocycleMatrixCp {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) :
    Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
  cocycleBaseChangeCp p (fun _ => U σ) 0

def senCocycleFibre {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (ζ : ℂ_[p])
    (σ : padicInertiaSubgroup p) : Matrix (Fin R) (Fin R) ℂ_[p] :=
  cocycleFibre p (fun _ => U σ) ζ (inertiaCyclotomicCharVal p σ)

def senCocycleJetMatrix {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (ζ : ℂ_[p])
    (σ : padicInertiaSubgroup p) : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) ℂ_[p] :=
  cocycleFirstJetAction p (fun _ => U σ) ζ (inertiaCyclotomicCharVal p σ)

def isSenGaloisData (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ U 1 = 1 ∧
  (∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ))) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j ∈ padicSeriesMaxIdeal p ^ k) ∧
  (∀ (n : ℕ) (ζ : ℂ_[p]), ζ ^ (p ^ n) = 1 → ∃ Hζ : Subgroup (padicInertiaSubgroup p),
    IsOpen (Hζ : Set (padicInertiaSubgroup p)) ∧ Hζ ≤ H0 ∧ (∀ σ ∈ Hζ, isOneModPow p n (inertiaCyclotomicCharVal p σ)) ∧
    (∃ (g0 : Matrix (Fin R) (Fin R) ℂ_[p]) (k0 : Fin R → ℕ), IsUnit g0 ∧ (∀ i, k0 i ≤ 1) ∧
      ∀ σ ∈ Hζ, senCocycleFibre p U ζ σ * g0.map (fun x => σ • x) =
        g0 * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k0 i)) ∧
    ∃ (g1 : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) ℂ_[p]) (k1 : Fin R ⊕ Fin R → ℕ), IsUnit g1 ∧
      ∀ σ ∈ Hζ, senCocycleJetMatrix p U ζ σ * g1.map (fun x => σ • x) =
        g1 * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k1 i))

def torsionPointRadius (n : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1)))

def senSemilinearAction (hp3 : 3 ≤ p) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) (v : Fin R → (rankOneBaseCp p).PS) : Fin R → (rankOneBaseCp p).PS :=
  (senCocycleMatrixCp p U σ).mulVec fun i => (multFormalGroupFunctions p hp3).act σ (v i)

def hasSenDerivative₂ (hp3 : 3 ≤ p) (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v w : Fin R → (rankOneBaseCp p).PS) : Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → senSemilinearAction p hp3 U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (senSemilinearAction p hp3 U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def isSenOperatorAtRadius₂ (hp3 : 3 ≤ p) (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) :
    Prop :=
  (∀ v w, hasSenDerivative₂ p hp3 r H U v w →
    w = fun i => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (v i) + (T.mulVec v) i) ∧
  ∀ v : Fin R → (rankOneBaseCp p).PS, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → (rankOneBaseCp p).PS),
      (∀ l, ∃ w, hasSenDerivative₂ p hp3 r H U (u l) w) ∧
      vectorGaussNorm r (fun i => v i - ∑ l, MvPowerSeries.C (a l) * u l i) < ε

def IsSenDataOfCocycle (hp3 : 3 ≤ p) {R : ℕ} (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3)) : Prop :=
  ∃ hR : D.R = R, D.H ≤ H0 ∧
    (∀ σ ∈ D.H, ∀ i j, D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = senCocycleMatrixCp p U σ i j) ∧
    ∀ n : ℕ,
      isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) D.H U fun i j => D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j)

def ExistsSenModuleOfTilt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (_TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isSenGaloisData p R H0 U →
    ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), IsSenDataOfCocycle p hp3 H0 U D

def senDataModuleLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (_TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isSenGaloisData p R H0 U →
    ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), IsSenDataOfCocycle p hp3 H0 U D ∧
      ∃ C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS,
      ∃ N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3),
        leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

def ExistsSenOperatorOfTilt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (_TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isSenGaloisData p R H0 U →
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (n1 : ℕ) (c : ℝ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      (∀ σ ∈ H, senCocycleMatrixCp p U σ * T.map ((multFormalGroupFunctions p hp3).act σ) =
        (senCocycleMatrixCp p U σ).map (fun f => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) + T * senCocycleMatrixCp p U σ) ∧
      (multFormalGroupData p hp3).n0 ≤ n1 ∧
      (∀ n, n1 ≤ n → ∀ i j, (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)) ∧
      ∀ n : ℕ, isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) H U T

def JetConditionOfTilt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (_TD : CyclotomicTiltData p Cb)
    (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS),
    isSenGaloisData p R H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    (∀ n : ℕ, isSenOperatorAtRadius₂ p hp3 (torsionPointRadius p n) H U T) →
    ∃ n1 : ℕ, (multFormalGroupData p hp3).n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p], (∀ t ∈ (rankOneBaseCp p).T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map (rankOneBaseCp p).E + T.map (fun f => taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def CharPNormalCosetFamily : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (_TD : CyclotomicTiltData p Cb)
    (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub →
    ∃ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb),
      IsOpen (H' : Set (baseGaloisGroup p)) ∧ H' ≤ H ∧ γ ∈ H' ∧ 1 ≤ m ∧
      ‖((inertiaCyclotomicChar p γ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(m : ℤ)) ∧
      (∀ σ ∈ H', ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) ∧
      isNullColMatrix B ∧ isNullColMatrix B' ∧ tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
      matrixSupNorm (B - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (B' - infiniteIdentityMatrix) < 1 ∧
      (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) ∧
      (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
        (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) ∧
      (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') ∧
      ∃ (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
        (∀ q ∈ Q, q ∈ cyclotomicCharKer p) ∧ (∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H') ∧
        Q.card = d ∧ (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) ∧
        0 ≤ ep ∧ ep < 1 / 8 ∧
        (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ ∧
        ∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))

def IsKummerCocycleOfPrime (π ζ : ℕ → ℂ_[p]) (c : padicInertiaSubgroup p → ℤ_[p]) : Prop :=
  π 0 = p ∧ (∀ n, π (n + 1) ^ p = π n) ∧ ζ 0 = 1 ∧ ζ 1 ≠ 1 ∧ (∀ n, ζ (n + 1) ^ p = ζ n) ∧
  ∀ (σ : padicInertiaSubgroup p) (n : ℕ), σ • π n = ζ n ^ ((c σ).appr n) * π n

def kummerCocycleMatrix (c : padicInertiaSubgroup p → ℤ_[p]) (σ : padicInertiaSubgroup p) : Matrix (Fin 2) (Fin 2) (padicIntSeries p) :=
  (!![inertiaCyclotomicCharVal p σ, c σ; 0, 1]).map MvPowerSeries.C

def KummerGaloisDataExample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p), ∃ (π ζ : ℕ → ℂ_[p]) (c : padicInertiaSubgroup p → ℤ_[p]),
    IsKummerCocycleOfPrime p π ζ c ∧ isSenGaloisData p 2 ⊤ (kummerCocycleMatrix p c) ∧
    ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleMatrix p c σ ≠ 1

def NonCyclotomicGaloisDataExample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p), ∃ (R : ℕ) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isSenGaloisData p R ⊤ U ∧ ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ U σ ≠ 1

end

end AbsoluteGrothendieck.SenDataFromTilt.Stmt
