import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo Matrix

noncomputable section

def wordLengthTwoToThree {h : ℕ} (w : nonemptyWordLe h 2) : nonemptyWordLe h 3 := ⟨w.1, w.2.1, w.2.2.trans (by norm_num)⟩

def isWordLeibniz {K : Type} [CommRing K] {h n : ℕ} (Θ : nonemptyWordLe h n → nonemptyWordLe h n → K) : Prop :=
  ∀ w u v z : nonemptyWordLe h n, z.1 = u.1 ++ v.1 →
    Θ w z = ∑ a, (if a.1 ++ v.1 = w.1 then Θ a u else 0) + ∑ b, (if u.1 ++ b.1 = w.1 then Θ b v else 0)

variable (p : ℕ) [Fact p.Prime]

def derivLengthThreeFixesRelator : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
    ∀ A3, isMagnusCoordAction p ρ μ 3 A3 → ∀ Θ3, isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3 →
      infiniteMatrixMulVec p Θ3 (fun w => padicIntToComplexPadic p (μ (w21_x gen) w.1)) =
        fun w => padicIntToComplexPadic p (μ (w21_x gen) w.1)

def derivLengthThreeBlockEq : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
    ∀ A3, isMagnusCoordAction p ρ μ 3 A3 → ∀ Θ3, isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3 →
      ∀ w w' : nonemptyWordLe (g * 2) 2, Θ3 (wordLengthTwoToThree w) (wordLengthTwoToThree w') = Θ w w'

def derivLengthThreeLeibniz : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    magnusDerivHypotheses p H0 V g gen ρ e μ A Θ →
    ∀ A3, isMagnusCoordAction p ρ μ 3 A3 → ∀ Θ3, isSenDerivMatrix p H0 (repMatrixComplexPadic p A3) Θ3 →
      isWordLeibniz Θ3

def relatorMagnusDegreeTwoUnit : Prop :=
  ∀ (V : Type) [Group V] [TopologicalSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (μ : V → List (Fin (g * 2)) → ℤ_[p]), isMagnusSeries p gen μ →
      (∀ j, μ (w21_x gen) [j] = 0) ∧
        IsUnit (Matrix.det (fun j k => padicIntToComplexPadic p (μ (w21_x gen) [j, k]) :
          Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p]))

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
