import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement


namespace AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
  MvPowerSeries Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ExistsFoxDataAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∃ H a U, FoxMagnusCoordinates p ρ α β x H a U

def ProjectorIdempotentKernelBoundAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∀ (hp2 : 2 ≤ p) H a U, FoxMagnusCoordinates p ρ α β x H a U → ∀ (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th →
      senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th ∧ ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z → z ≠ 0 →
        g + m ≤ Module.finrank ℂ_[p]
          (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th))))

def CuspRelationsAtTorsionPointsAtEveryPrime : Prop := SenDerivativeProperty p → ∀ (hp2 : 2 ≤ p) (g m : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))),
    ModN p H a U → ∀ (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th →
      senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th →
      (senMatrixConstTerm p Th).rank = g + m ∧
      (∀ z, isLevelTorsionPoint p k z → seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) =
        seriesMatrixEval p (zeroCuspCoords p z) (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th)) ∧
      ∃ (s : Fin (g * 2) → ℂ_[p]) (q : Fin (g * 2) → Fin (g * 2) → ZMod (p ^ k))
        (π : Equiv.Perm (Fin (g * 2))), (∀ i, s i ≠ 0) ∧
        ∀ y, (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) → (∀ c, y (cu g c) = 0) ∧
          ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z →
          (∀ c, seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ Pi.single (cu g c) 1 = 0 ∧
            seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th)) *ᵥ Pi.single (cu g c) 1 = 0) ∧
          ∃ r0 r1 : Fin (g * 2 + m) → ℂ_[p],
            (∀ i, r0 (ab m i) = s i * (∏ l, (1 + z (ab m l)) ^ (q i l).val) * z (ab m (π i))) ∧
            seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ r0 = 0 ∧
            seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ r1 +
              seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th)) *ᵥ r0 = 0

def ProjDerivProjVanishesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∀ (hp2 : 2 ≤ p) H a U, FoxMagnusCoordinates p ρ α β x H a U → ∀ (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) Th →
      ∀ y, (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) → (∀ c, y (cu g c) = 0) ∧
        senMatrixConstTerm p Th * firstOrderMatrixCombination p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th y * senMatrixConstTerm p Th = 0

def G4N_Cut_atEveryPrime : Prop := ExistsFoxDataAtEveryPrime p → ProjDerivProjVanishesAtEveryPrime p → SenDerivativeProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∀ μ A Θ, IsMagnusSeries₂ p (bs α β x) μ → isMagnusCoordAction p ρ μ 2 A → isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ →
      ∀ y, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → (∀ c, y (cu g c) = 0) ∧
        lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0

def G6N_Cut_atEveryPrime : Prop := SenDerivativeProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∀ μ A Θ, IsMagnusSeries₂ p (bs α β x) μ → isMagnusCoordAction p ρ μ 2 A → isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ →
      (∀ y, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → (∀ c, y (cu g c) = 0) ∧
        lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0) →
      ∀ y y' u, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → Matrix.vecMul y' (lengthOneBlock p Θ) = 0 →
        (lengthOneBlock p Θ).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θ (wordOfPair i l) (wordOfLetter j) * u j = 0

end

end AbsoluteGrothendieck.MagnusFoxCusps
