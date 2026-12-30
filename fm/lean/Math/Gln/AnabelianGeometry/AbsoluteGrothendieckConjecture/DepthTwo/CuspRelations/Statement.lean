import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def oneSubSenMatrix {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p]) :=
  1 - senMatrixSeries p c Th

def seriesMatrixEval {h R : ℕ} (z : Fin h → ℂ_[p]) (F : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) :
    Matrix (Fin R) (Fin R) ℂ_[p] :=
  Matrix.of fun i j => evalCpPowerSeries p z (F i j)

def seriesVectorEval {h R : ℕ} (z : Fin h → ℂ_[p]) (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) :
    Fin R → ℂ_[p] :=
  fun i => evalCpPowerSeries p z (v i)

def directionalDerivation {h : ℕ} (y : Fin h → ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries (Fin h) ℂ_[p] :=
  ∑ i, y i • invariantDerivationPadicComplex p i f

def directionalDerivationMatrix {h R : ℕ} (y : Fin h → ℂ_[p]) (F : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p]) :=
  Matrix.of fun i j => directionalDerivation p y (F i j)

def directionalDerivationVector {h R : ℕ} (y : Fin h → ℂ_[p]) (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) :
    Fin R → MvPowerSeries (Fin h) ℂ_[p] :=
  fun i => directionalDerivation p y (v i)

def firstOrderMatrixCombination {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (y : Fin h → ℂ_[p]) : Matrix (Fin R) (Fin R) ℂ_[p] :=
  ∑ l, y l • senMatrixLinearCoeff p c Th l

def logOneAddXPadicComplex {h : ℕ} (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun M => if M = Finsupp.single i (M i) ∧ 0 < M i then
    (-1 : ℂ_[p]) ^ (M i + 1) / (M i : ℂ_[p]) else 0

def logDerivation {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries (Fin h) ℂ_[p] :=
  ∑ i, ∑ j, P i j • (logOneAddXPadicComplex p i * invariantDerivationPadicComplex p j f)

def seriesToPadicComplex {h : ℕ} (f : padicIntMvPowerSeries p h) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun M => (rankOneBaseCp p).ι (coeff M f)

def senProjIdempotent : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th

def senProjRank : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      (senMatrixConstTerm p Th).rank = g

def senJetIndependence : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
    ∀ (m : ℕ) (Th' : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th' → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U m) Th' →
      senMatrixConstTerm p Th = senMatrixConstTerm p Th' ∧
        ∀ l, senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 k) Th l = senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 m) Th' l

def projSandwichZeroOfMinors : Prop :=
  ∀ (K : Type) [Field K] (g : ℕ) (P D : Matrix (Fin (g * 2)) (Fin (g * 2)) K),
    P * P = P → P.rank ≤ g →
    (∀ I J : Finset (Fin (g * 2)), I.card = g + 1 → J.card = g + 1 →
      minorEpsCoeff (g + 1) (1 - P) (-D) I J = 0) →
    P * D * P = 0

def firstOrderMinorBound : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (C0 : ℝ) (y : Fin (g * 2) → ℂ_[p]), ∃ C : ℝ,
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      matrixSupNorm Th ≤ (p : ℝ) ^ ((k : ℝ) + C0) → (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
      ∀ I J : Finset (Fin (g * 2)), I.card = g + 1 → J.card = g + 1 →
        ‖minorEpsCoeff (g + 1) (1 - senMatrixConstTerm p Th) (-firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Th y) I J‖ ≤
          (p : ℝ) ^ (C - (k : ℝ))

def torsionPointKernelRank : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      ∀ z : Fin (g * 2) → ℂ_[p], isLevelTorsionPoint p k z → z ≠ 0 →
        g * 2 - g ≤ Module.finrank ℂ_[p]
          (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th))))

def idempotentKernelRank : Prop :=
  ∀ (K : Type) [Field K] (g : ℕ) (P : Matrix (Fin (g * 2)) (Fin (g * 2)) K),
    P * P = P → P.rank = g →
    g * 2 - g ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' (1 - P)))

def oneSubSenMatrixAtZero : Prop :=
  ∀ (h R : ℕ) (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (y : Fin h → ℂ_[p]),
    seriesMatrixEval p 0 (oneSubSenMatrix p c Th) = 1 - senMatrixConstTerm p Th ∧
      seriesMatrixEval p 0 (directionalDerivationMatrix p y (oneSubSenMatrix p c Th)) = -firstOrderMatrixCombination p c Th y

def minorsTateGaussBound : Prop :=
  ∀ (hp2 : p ≠ 2) (h R m k : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
    isNullColMatrix Th → ∀ I J : Finset (Fin R),
      sortedMinor m (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) I J ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) (sortedMinor m (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) I J) ≤
          (max 1 (matrixSupNorm Th)) ^ m

def evalCommutesWithMinors : Prop :=
  ∀ (h R m k : ℕ) (F : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])),
    (∀ i j, F i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) →
    ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → ∀ (y : Fin h → ℂ_[p]) (I J : Finset (Fin R)),
      evalCpPowerSeries p z (sortedMinor m F I J) = sortedMinor m (seriesMatrixEval p z F) I J ∧
        evalCpPowerSeries p z (directionalDerivation p y (sortedMinor m F I J)) =
          minorEpsCoeff m (seriesMatrixEval p z F) (seriesMatrixEval p z (directionalDerivationMatrix p y F)) I J

def cuspRelations : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      ∃ (s : Fin (g * 2) → ℂ_[p]) (q : Fin (g * 2) → Fin (g * 2) → ZMod (p ^ k))
        (π : Equiv.Perm (Fin (g * 2))) (rh : Fin (g * 2) → MvPowerSeries (Fin (g * 2)) ℂ_[p]),
        (∀ i, s i ≠ 0) ∧ (∀ i, rh i ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k)) ∧
        (∀ z, isLevelTorsionPoint p k z → ∀ i,
          evalCpPowerSeries p z (rh i) = s i * (∏ m, (1 + z m) ^ (q i m).val) * z (π i)) ∧
        ∀ y : Fin (g * 2) → ℂ_[p], (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) → ∀ z, isLevelTorsionPoint p k z →
          seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ seriesVectorEval p z rh = 0 ∧
          seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ seriesVectorEval p z (directionalDerivationVector p y rh) +
            seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) *ᵥ seriesVectorEval p z rh = 0

def foxDerivativeEigenvector : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∃ (rh : Fin (g * 2) → padicIntMvPowerSeries p (g * 2)) (s : Fin (g * 2) → ℂ_[p])
      (q : (k : ℕ) → Fin (g * 2) → Fin (g * 2) → ZMod (p ^ k)) (π : Equiv.Perm (Fin (g * 2))),
      (∀ i, s i ≠ 0) ∧
      (∀ (k : ℕ) (z : Fin (g * 2) → ℂ_[p]), isLevelTorsionPoint p k z → ∀ i,
        evalPadicIntSeries p z (rh i) = s i * (∏ m, (1 + z m) ^ (q k i m).val) * z (π i)) ∧
      (∀ i m, coeff (Finsupp.single m 1) (seriesToPadicComplex p (rh i)) = if m = π i then s i else 0) ∧
      ∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (rh j)) = fun i => inertiaCyclotomicCharVal p σ • rh i

def eigenvectorLogDerivationEq : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
    ∀ (k : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      ∀ v : Fin (g * 2) → padicIntMvPowerSeries p (g * 2),
        (∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) →
        oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th *ᵥ (fun i => seriesToPadicComplex p (v i)) =
          fun i => logDerivation p (senMatrixConstTerm p Th) (seriesToPadicComplex p (v i))

def logDerivationVanishesAtTorsion : Prop :=
  ∀ (h k : ℕ) (P : Matrix (Fin h) (Fin h) ℂ_[p]) (y : Fin h → ℂ_[p])
    (f : MvPowerSeries (Fin h) ℂ_[p]), f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) →
    (∀ j, ∑ i, y i * P i j = 0) → ∀ z, isLevelTorsionPoint p k z →
      evalCpPowerSeries p z (logDerivation p P f) = 0 ∧ evalCpPowerSeries p z (directionalDerivation p y (logDerivation p P f)) = 0

def cuspRelationsOfParts : Prop :=
  foxDerivativeEigenvector p → eigenvectorLogDerivationEq p → logDerivationVanishesAtTorsion p → cuspRelations p

def firstOrderMinorBoundOfParts : Prop :=
  senProjIdempotent p → senProjRank p → torsionPointKernelRank p → idempotentKernelRank →
    oneSubSenMatrixAtZero p → minorsTateGaussBound p → evalCommutesWithMinors p → cuspRelations p →
    minorsVanishOfKerRank → firstOrderMinorIdentityOfKerRank → divisionAtTorsionPoints p → augmentationBoundAtTorsionPoints p → firstOrderMinorBound p

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
