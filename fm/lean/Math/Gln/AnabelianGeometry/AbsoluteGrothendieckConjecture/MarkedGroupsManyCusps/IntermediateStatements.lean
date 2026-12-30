import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthThreeStatement
namespace AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
  MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def gn {V : Type} {g : ℕ} (α β : Fin g → V) : Fin g × Fin 2 → V := fun q => ![α q.1, β q.1] q.2
def bs {V : Type} [Group V] {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V) :
    Fin (g * 2 + m) → (⊤ : Subgroup V) :=
  Fin.append (surfaceBasisTop (gn α β)) fun c => ⟨x c.castSucc, Subgroup.mem_top _⟩
abbrev ab {g : ℕ} (m : ℕ) (i : Fin (g * 2)) : Fin (g * 2 + m) := Fin.castAdd m i
abbrev cu (g : ℕ) {m : ℕ} (c : Fin m) : Fin (g * 2 + m) := Fin.natAdd (g * 2) c
def zeroCuspCoords {g m : ℕ} (z : Fin (g * 2 + m) → ℂ_[p]) : Fin (g * 2 + m) → ℂ_[p] :=
  Fin.append (fun i => z (ab m i)) fun _ => 0

def ModN {g m : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))) : Prop :=
  isSemilinearModuleData p H a U ∧
  (∀ σ ∈ H, (∀ i c, a σ (ab m i) (cu g c) = 0) ∧
    (∀ i j, coeff 0 (U σ (ab m i) (ab m j)) = a σ (ab m j) (ab m i)) ∧
    (∀ i c, coeff 0 (U σ (ab m i) (cu g c)) = 0) ∧
    (∀ i j (M : Fin (g * 2 + m) →₀ ℕ) c, M (cu g c) ≠ 0 → coeff M (U σ i j) = 0) ∧
    ∀ c, U σ *ᵥ (fun j => galoisSubst p a σ ((((1 + X (cu g c) : padicIntMvPowerSeries p (g * 2 + m))) • Pi.single (cu g c) 1 :
        Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m)) j)) =
      fun i => inertiaCyclotomicCharVal p σ • ((((1 + X (cu g c) : padicIntMvPowerSeries p (g * 2 + m))) • Pi.single (cu g c) 1 :
        Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m)) i)) ∧
  ∃ (rh : Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m)) (s : Fin (g * 2) → ℂ_[p])
    (q : (k : ℕ) → Fin (g * 2) → Fin (g * 2) → ZMod (p ^ k)) (π : Equiv.Perm (Fin (g * 2))),
    (∀ i, s i ≠ 0) ∧ (∀ c, rh (cu g c) = 1) ∧
    (∀ i (M : Fin (g * 2 + m) →₀ ℕ) c, M (cu g c) ≠ 0 → coeff M (rh i) = 0) ∧
    (∀ (k : ℕ) z, isLevelTorsionPoint p k z → ∀ i, evalPadicIntSeries p z (rh (ab m i)) =
      s i * (∏ l, (1 + z (ab m l)) ^ (q k i l).val) * z (ab m (π i))) ∧
    (∀ i l, coeff (Finsupp.single (ab m l) 1) (seriesToPadicComplex p (rh (ab m i))) = if l = π i then s i else 0) ∧
    ∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (rh j)) = fun i => inertiaCyclotomicCharVal p σ • rh i

def IsMagnusSeries₂ {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (μ : V → List (Fin R) → ℤ_[p]) : Prop :=
  (∀ w, Continuous fun v => μ v w) ∧ (∀ v, μ v [] = 1) ∧
    (∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) ∧ ∀ i, μ (b i : V) = wordSeriesOnePlusX i

def FoxMagnusCoordinates {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] (ρ : H0 →* MulAut V)
    {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))) : Prop :=
  H ≤ H0 ∧ ModN p H a U ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
    (∀ ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → (∀ c, ψ ⟨x c, Subgroup.mem_top _⟩ = 1) →
      ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j, φ ⟨ρ σ (bs α β x j : V), Subgroup.mem_top _⟩ =
        ∑ i, φ (bs α β x i) * evalPadicIntSeries p (fun k => (ψ (bs α β x k) : ℂ_[p]) - 1) (U σ i j)) ∧
    ∀ μ, IsMagnusSeries₂ p (bs α β x) μ → (∀ l j, coeff 0 (U σ l j) = μ (ρ σ (bs α β x j : V)) [l]) ∧
      ∀ k l j, coeff (Finsupp.single (ab m k) 1) (U σ l j) = μ (ρ σ (bs α β x j : V)) [ab m k, l]

def ExistsFoxData : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∃ H a U, FoxMagnusCoordinates p ρ α β x H a U
def SenDerivativeProperty : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (H H1 H2 : Subgroup (padicInertiaSubgroup p))
    (V : padicInertiaSubgroup p → I → I → ℂ_[p]) (V' : padicInertiaSubgroup p → J → J → ℂ_[p]) (Θ : I → I → ℂ_[p])
    (Θ' : J → J → ℂ_[p]) (L : J → I → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H1 → H ≤ H2 →
    (∀ σ ∈ H, ∀ j i, ∑ i', padicIntToComplexPadic p (L j i') * V σ i' i = ∑ j', V' σ j j' * padicIntToComplexPadic p (L j' i)) →
    isSenDerivMatrix p H1 V Θ → isSenDerivMatrix p H2 V' Θ' →
    ∀ j i, ∑ i', padicIntToComplexPadic p (L j i') * Θ i' i = ∑ j', Θ' j j' * padicIntToComplexPadic p (L j' i)
def ProjectorIdempotentKernelBound : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ (hp2 : p ≠ 2) H a U, FoxMagnusCoordinates p ρ α β x H a U → ∀ (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th ∧ ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z → z ≠ 0 →
        g + m ≤ Module.finrank ℂ_[p]
          (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th))))

def CuspRelationsAtTorsionPoints : Prop := SenDerivativeProperty p → ∀ (hp2 : p ≠ 2) (g m : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))),
    ModN p H a U → ∀ (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th →
      (senMatrixConstTerm p Th).rank = g + m ∧
      (∀ z, isLevelTorsionPoint p k z → seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) =
        seriesMatrixEval p (zeroCuspCoords p z) (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) ∧
      ∃ (s : Fin (g * 2) → ℂ_[p]) (q : Fin (g * 2) → Fin (g * 2) → ZMod (p ^ k))
        (π : Equiv.Perm (Fin (g * 2))), (∀ i, s i ≠ 0) ∧
        ∀ y, (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) → (∀ c, y (cu g c) = 0) ∧
          ∀ z, isLevelTorsionPoint p k z → zeroCuspCoords p z = z →
          (∀ c, seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ Pi.single (cu g c) 1 = 0 ∧
            seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) *ᵥ Pi.single (cu g c) 1 = 0) ∧
          ∃ r0 r1 : Fin (g * 2 + m) → ℂ_[p],
            (∀ i, r0 (ab m i) = s i * (∏ l, (1 + z (ab m l)) ^ (q i l).val) * z (ab m (π i))) ∧
            seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ r0 = 0 ∧
            seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ r1 +
              seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) *ᵥ r0 = 0
def FN_Cut : Prop := ∀ (K : Type) [Field K] (R g : ℕ) (P D : Matrix (Fin R) (Fin R) K),
    P * P = P → P.rank + g ≤ R → (∀ I J : Finset (Fin R), I.card = g + 1 → J.card = g + 1 →
      minorEpsCoeff (g + 1) (1 - P) (-D) I J = 0) → P * D * P = 0
def ProjDerivProjVanishes : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ (hp2 : p ≠ 2) H a U, FoxMagnusCoordinates p ρ α β x H a U → ∀ (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p]),
      isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th →
      ∀ y, (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) → (∀ c, y (cu g c) = 0) ∧
        senMatrixConstTerm p Th * firstOrderMatrixCombination p (sharpRootEpsilonSubOne p hp2 k) Th y * senMatrixConstTerm p Th = 0
def G4N_Cut : Prop := ExistsFoxData p → ProjDerivProjVanishes p → SenDerivativeProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ μ A Θ, IsMagnusSeries₂ p (bs α β x) μ → isMagnusCoordAction p ρ μ 2 A → isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ →
      ∀ y, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → (∀ c, y (cu g c) = 0) ∧
        lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0
def G6N_Cut : Prop := SenDerivativeProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ μ A Θ, IsMagnusSeries₂ p (bs α β x) μ → isMagnusCoordAction p ρ μ 2 A → isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ →
      (∀ y, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → (∀ c, y (cu g c) = 0) ∧
        lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0) →
      ∀ y y' u, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → Matrix.vecMul y' (lengthOneBlock p Θ) = 0 →
        (lengthOneBlock p Θ).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θ (wordOfPair i l) (wordOfLetter j) * u j = 0
end
end AbsoluteGrothendieck.MagnusFoxCusps
