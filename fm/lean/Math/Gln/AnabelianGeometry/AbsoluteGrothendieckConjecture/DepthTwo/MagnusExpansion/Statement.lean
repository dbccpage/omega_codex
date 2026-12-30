import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

abbrev nonemptyWordLe (h n : ℕ) : Type := {w : List (Fin h) // 1 ≤ w.length ∧ w.length ≤ n}

instance nonemptyWordLe_finite (h n : ℕ) : Finite (nonemptyWordLe h n) :=
  Set.Finite.to_subtype (s := {w : List (Fin h) | 1 ≤ w.length ∧ w.length ≤ n})
    ((List.finite_length_le (α := Fin h) (n := n)).subset fun _ hw => hw.2)

instance nonemptyWordLe_fintype (h n : ℕ) : Fintype (nonemptyWordLe h n) := Fintype.ofFinite _

def wordSeriesMul {R : Type} [CommRing R] {h : ℕ} (x y : List (Fin h) → R) : List (Fin h) → R :=
  fun w => ∑ i ∈ Finset.range (w.length + 1), x (w.take i) * y (w.drop i)

def wordSeriesOnePlusX {R : Type} [CommRing R] {h : ℕ} (i : Fin h) : List (Fin h) → R :=
  fun w => if w = [] ∨ w = [i] then 1 else 0

variable (p : ℕ) [Fact p.Prime]

abbrev padicIntToComplexPadic (z : ℤ_[p]) : ℂ_[p] := (rankOneBaseCp p).ι z

def isMagnusSeries {V : Type} [Group V] [TopologicalSpace V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (μ : V → List (Fin (g * 2)) → ℤ_[p]) : Prop :=
  (∀ w, Continuous fun v => μ v w) ∧ (∀ v, μ v [] = 1) ∧
    (∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) ∧
    ∀ i, μ (surfaceBasisTop gen i : V) = wordSeriesOnePlusX i

def magnusCoordCombination {V : Type} {h : ℕ} (μ : V → List (Fin h) → ℤ_[p]) (d : nonemptyWordLe h 2 → ℂ_[p]) :
    V → ℂ_[p] :=
  fun v => ∑ w, d w * padicIntToComplexPadic p (μ v w.1)

def isContinuousPadicRep {I : Type} [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) : Prop :=
  (∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * U τ) ∧
    ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ U σ i j - (1 : Matrix I I ℤ_[p]) i j

def repMatrixComplexPadic {I : Type} (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) : padicInertiaSubgroup p → I → I → ℂ_[p] :=
  fun σ i j => padicIntToComplexPadic p (U σ i j)

def isMagnusCoordAction {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {h : ℕ}
    (ρ : H0 →* MulAut V) (μ : V → List (Fin h) → ℤ_[p]) (n : ℕ)
    (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe h n) (nonemptyWordLe h n) ℤ_[p]) : Prop :=
  (∀ σ : H0, ∀ v w, μ (ρ σ v) w.1 = ∑ w', A σ w w' * μ v w'.1) ∧
    (∀ σ w w', w.1.length < w'.1.length → A σ w w' = 0) ∧ isContinuousPadicRep p H0 A

def isDiagonalisableIntEigen {I : Type} (Θ : I → I → ℂ_[p]) : Prop :=
  ∃ (m : ℕ) (e : Fin m → I → ℂ_[p]) (k : Fin m → ℤ),
    (∀ l, infiniteMatrixMulVec p Θ (e l) = (k l : ℂ_[p]) • e l) ∧
      ∀ v : I → ℂ_[p], ∃ t : Fin m → ℂ_[p], v = ∑ l, t l • e l

def existsMagnusSeries : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V),
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → ∃ μ, isMagnusSeries p gen μ

def cubeVanishingIsCoordCombination : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V),
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → ∀ μ, isMagnusSeries p gen μ →
      ∀ f : V → ℂ_[p], vanishesOnAugmentationCube p f → ∃ d, f = magnusCoordCombination p μ d

def coordCombinationVanishesOnCube : Prop :=
  ∀ (V : Type) [Group V] [TopologicalSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (μ : V → List (Fin (g * 2)) → ℤ_[p]), isMagnusSeries p gen μ →
      ∀ d, vanishesOnAugmentationCube p (magnusCoordCombination p μ d)

def magnusActionIsRep : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V),
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → ∀ μ, isMagnusSeries p gen μ →
      ∀ n : ℕ, ∃ A, isMagnusCoordAction p ρ μ n A

def derivLengthTwoDiagonalisable : Prop :=
  foxDerivProjectionVanishing p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V),
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → ∀ μ, isMagnusSeries p gen μ →
      ∀ A, isMagnusCoordAction p ρ μ 2 A →
        ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H0 ∧
          ∃ Θ, isSenDerivMatrix p H1 (repMatrixComplexPadic p A) Θ ∧ isDiagonalisableIntEigen p Θ

def senConverseIntWeights : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    p ≠ 2 → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → isDiagonalisableIntEigen p Θ →
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧
      ∃ (m : ℕ) (c : Fin m → I → ℂ_[p]) (k : Fin m → ℤ),
        (∀ l, ∀ σ ∈ H', ∀ j', ∑ j, c l j * repMatrixComplexPadic p U σ j j' =
          cyclotomicCharPow p σ (k l) * (σ • c l j')) ∧
        ∀ d : I → ℂ_[p], ∃ t : Fin m → ℂ_[p], d = ∑ l, t l • c l

def eigenCovectorTransfer : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] (h : ℕ)
    (ρ : H0 →* MulAut V) (μ : V → List (Fin h) → ℤ_[p])
    (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℤ_[p]),
    (∀ σ : H0, ∀ v w, μ (ρ σ v) w.1 = ∑ w', A σ w w' * μ v w'.1) →
    ∀ (H' : Subgroup (padicInertiaSubgroup p)) (m : ℕ) (c : Fin m → nonemptyWordLe h 2 → ℂ_[p]) (k : Fin m → ℤ),
      (∀ l, ∀ σ ∈ H', ∀ j', ∑ j, c l j * repMatrixComplexPadic p A σ j j' =
        cyclotomicCharPow p σ (k l) * (σ • c l j')) →
      (∀ d : nonemptyWordLe h 2 → ℂ_[p], ∃ t : Fin m → ℂ_[p], d = ∑ l, t l • c l) →
      (∀ l, ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → ∀ v : V,
        magnusCoordCombination p μ (c l) (ρ σ v) =
          cyclotomicCharPow p (σ : padicInertiaSubgroup p) (k l) * ((σ : padicInertiaSubgroup p) • magnusCoordCombination p μ (c l) v)) ∧
      ∀ d, ∃ t : Fin m → ℂ_[p], magnusCoordCombination p μ d = fun v => ∑ l, t l * magnusCoordCombination p μ (c l) v

def wordOfLetter {h : ℕ} (i : Fin h) : nonemptyWordLe h 2 := ⟨[i], by simp⟩

def wordOfPair {h : ℕ} (i l : Fin h) : nonemptyWordLe h 2 := ⟨[i, l], by simp⟩

def lengthOneBlock {h : ℕ} (Θ : nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℂ_[p]) : Matrix (Fin h) (Fin h) ℂ_[p] :=
  fun i j => Θ (wordOfLetter i) (wordOfLetter j)

def degreeRaisingContraction {h : ℕ} (Θ : nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℂ_[p]) (y : Fin h → ℂ_[p]) :
    Matrix (Fin h) (Fin h) ℂ_[p] :=
  fun i j => ∑ l, y l * Θ (wordOfPair l i) (wordOfLetter j)

def magnusDerivHypotheses (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] (g : ℕ)
    (gen : Fin g × Fin 2 → V) (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V)
    (μ : V → List (Fin (g * 2)) → ℤ_[p])
    (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p])
    (Θ : nonemptyWordLe (g * 2) 2 → nonemptyWordLe (g * 2) 2 → ℂ_[p]) : Prop :=
  p ≠ 2 ∧ oneCuspSurfaceHypotheses p H0 V g gen ρ e ∧ isMagnusSeries p gen μ ∧ isMagnusCoordAction p ρ μ 2 A ∧
    isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ

def continuousRepHasDerivative : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]), p ≠ 2 → IsOpen (Hr : Set (padicInertiaSubgroup p)) →
      isContinuousPadicRep p Hr U → ∃ Θ, isSenDerivMatrix p Hr (repMatrixComplexPadic p U) Θ

def derivLengthTwoTensorSum : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
      (∀ i j m, Θ (wordOfLetter i) (wordOfPair j m) = 0) ∧
      ∀ i l j m, Θ (wordOfPair i l) (wordOfPair j m) =
        lengthOneBlock p Θ i j * (if l = m then 1 else 0) + (if i = j then 1 else 0) * lengthOneBlock p Θ l m

def isDiagonalisableZeroOne {h : ℕ} (T : Matrix (Fin h) (Fin h) ℂ_[p]) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin h → ℂ_[p]) (k : Fin m → ℤ),
    (∀ l, k l = 0 ∨ k l = 1) ∧ (∀ l, T.mulVec (e l) = (k l : ℂ_[p]) • e l) ∧
      ∀ v : Fin h → ℂ_[p], ∃ t : Fin m → ℂ_[p], v = ∑ l, t l • e l

def linearBlockDiagonalisableZeroOne : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ → isDiagonalisableZeroOne p (lengthOneBlock p Θ)

def existsFoxDataFreeBasis : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V),
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → ∃ H a U, basisFoxMatrixData p H0 gen ρ H a U

def projContractionProjEqZero : Prop :=
  foxDerivProjectionVanishing p → existsFoxDataFreeBasis p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ → ∀ y : Fin (g * 2) → ℂ_[p],
      Matrix.vecMul y (lengthOneBlock p Θ) = 0 →
        lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0

def derivDegreeRaisingSymmPart : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
      ∀ i l j, Θ (wordOfPair i l) (wordOfLetter j) + Θ (wordOfPair l i) (wordOfLetter j) =
        (if j = l then lengthOneBlock p Θ i j else 0) + (if j = i then lengthOneBlock p Θ l j else 0) -
          (if i = l then lengthOneBlock p Θ i j else 0)

def derivKernelBlockEqZero : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
    (∀ i l j, Θ (wordOfPair i l) (wordOfLetter j) + Θ (wordOfPair l i) (wordOfLetter j) =
      (if j = l then lengthOneBlock p Θ i j else 0) + (if j = i then lengthOneBlock p Θ l j else 0) -
        (if i = l then lengthOneBlock p Θ i j else 0)) →
    (∀ y : Fin (g * 2) → ℂ_[p], Matrix.vecMul y (lengthOneBlock p Θ) = 0 →
      lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0) →
    ∀ y y' u : Fin (g * 2) → ℂ_[p],
      Matrix.vecMul y (lengthOneBlock p Θ) = 0 → Matrix.vecMul y' (lengthOneBlock p Θ) = 0 →
      (lengthOneBlock p Θ).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θ (wordOfPair i l) (wordOfLetter j) * u j = 0

def WordBlockMatrixDiagonalisable : Prop :=
  ∀ (h : ℕ) (Θ : nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℂ_[p]),
    (∀ i j m, Θ (wordOfLetter i) (wordOfPair j m) = 0) →
    (∀ i l j m, Θ (wordOfPair i l) (wordOfPair j m) =
      lengthOneBlock p Θ i j * (if l = m then 1 else 0) + (if i = j then 1 else 0) * lengthOneBlock p Θ l m) →
    isDiagonalisableZeroOne p (lengthOneBlock p Θ) →
    (∀ y : Fin h → ℂ_[p], Matrix.vecMul y (lengthOneBlock p Θ) = 0 →
      lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0) →
    (∀ i l j, Θ (wordOfPair i l) (wordOfLetter j) + Θ (wordOfPair l i) (wordOfLetter j) =
      (if j = l then lengthOneBlock p Θ i j else 0) + (if j = i then lengthOneBlock p Θ l j else 0) -
        (if i = l then lengthOneBlock p Θ i j else 0)) →
    (∀ y y' u : Fin h → ℂ_[p], Matrix.vecMul y (lengthOneBlock p Θ) = 0 →
      Matrix.vecMul y' (lengthOneBlock p Θ) = 0 → (lengthOneBlock p Θ).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θ (wordOfPair i l) (wordOfLetter j) * u j = 0) →
    isDiagonalisableIntEigen p Θ

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
