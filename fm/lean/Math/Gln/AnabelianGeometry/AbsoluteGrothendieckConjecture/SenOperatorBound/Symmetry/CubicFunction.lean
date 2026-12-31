import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveElements.CoordinateProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Differences

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorTraceBound.Pr
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
  {μ : F → List (Fin R) → ℤ_[p]}

def magnusLinearForm (μ : F → List (Fin R) → ℤ_[p]) (φ : Fin R → ℂ_[p]) (x : F) : ℂ_[p] :=
  ∑ a, φ a * padicIntToComplexPadic p (μ x [a])
def magnusBilinearForm (μ : F → List (Fin R) → ℤ_[p]) (φ ψ : Fin R → ℂ_[p]) (y : F) : ℂ_[p] :=
  ∑ b, ∑ c, φ b * ψ c * padicIntToComplexPadic p (μ y [b, c])
def magnusCubicFunction (μ : F → List (Fin R) → ℤ_[p]) (φ φ' ψ : Fin R → ℂ_[p]) (x : F) : ℂ_[p] :=
  ∑ a, ∑ b, ∑ c, φ a * φ' b * ψ c * (padicIntToComplexPadic p (μ x [a, b, c]) + padicIntToComplexPadic p (μ x [b, a, c]) +
    if a = b then padicIntToComplexPadic p (μ x [a, c]) else 0)

theorem magnus_mul_length_one (hμ : IsMagnusSeries₂ p b μ) (x y : F) (a : Fin R) : μ (x * y) [a] = μ x [a] + μ y [a] := by
  simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm]

theorem magnus_mul_length_two (hμ : IsMagnusSeries₂ p b μ) (x y : F) (a c : Fin R) :
    μ (x * y) [a, c] = μ x [a, c] + μ x [a] * μ y [c] + μ y [a, c] := by
  simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1]; ring

theorem magnus_mul_length_three (hμ : IsMagnusSeries₂ p b μ) (x y : F) (a c d : Fin R) :
    μ (x * y) [a, c, d] = μ x [a, c, d] + μ x [a, c] * μ y [d] + μ x [a] * μ y [c, d] +
      μ y [a, c, d] := by
  simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1]; ring

theorem magnusLinearForm_mul (hμ : IsMagnusSeries₂ p b μ) (φ : Fin R → ℂ_[p]) (x y : F) :
    magnusLinearForm p μ φ (x * y) = magnusLinearForm p μ φ x + magnusLinearForm p μ φ y := by
  simp only [magnusLinearForm, magnus_mul_length_one p hμ, map_add, mul_add, Finset.sum_add_distrib]

theorem f_formula (hμ : IsMagnusSeries₂ p b μ)
    (hd : Dense ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F))
    (φ φ' ψ : Fin R → ℂ_[p]) (x y : F) :
    magnusCubicFunction p μ φ φ' ψ (x * y) - magnusCubicFunction p μ φ φ' ψ x =
      magnusLinearForm p μ φ x * magnusLinearForm p μ φ' x * magnusLinearForm p μ ψ y + magnusLinearForm p μ φ x * magnusBilinearForm p μ φ' ψ y +
        magnusLinearForm p μ φ' x * magnusBilinearForm p μ φ ψ y + magnusCubicFunction p μ φ φ' ψ y := by
  set m : F → List (Fin R) → ℂ_[p] := fun z w => padicIntToComplexPadic p (μ z w) with hm
  have hs : ∀ a c d : Fin R, (m (x * y) [a, c, d] + m (x * y) [c, a, d] +
      if a = c then m (x * y) [a, d] else 0) =
      (m x [a, c, d] + m x [c, a, d] + if a = c then m x [a, d] else 0) +
        m x [a] * m x [c] * m y [d] + m x [a] * m y [c, d] + m x [c] * m y [a, d] +
        (m y [a, c, d] + m y [c, a, d] + if a = c then m y [a, d] else 0) := by
    intro a c d
    have sh := congrArg (padicIntToComplexPadic p) ((magnus_mul_eq_coordinateProductCombination hμ hd x).1 a c)
    simp only [coordinateProductCombination, map_add, map_mul, apply_ite (padicIntToComplexPadic p), map_zero] at sh
    simp only [hm, magnus_mul_length_three p hμ, magnus_mul_length_two p hμ, map_add, map_mul]
    split_ifs at sh ⊢ with hac
    · linear_combination (-(padicIntToComplexPadic p (μ y [d]))) * sh
    · linear_combination (-(padicIntToComplexPadic p (μ y [d]))) * sh
  have e1 : magnusLinearForm p μ φ x * magnusLinearForm p μ φ' x * magnusLinearForm p μ ψ y =
      ∑ a, ∑ c, ∑ d, φ a * φ' c * ψ d * (m x [a] * m x [c] * m y [d]) := by
    simp only [magnusLinearForm]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by simp only [hm]; ring
  have e2 : magnusLinearForm p μ φ x * magnusBilinearForm p μ φ' ψ y =
      ∑ a, ∑ c, ∑ d, φ a * φ' c * ψ d * (m x [a] * m y [c, d]) := by
    simp only [magnusLinearForm, magnusBilinearForm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by simp only [hm]; ring
  have e3 : magnusLinearForm p μ φ' x * magnusBilinearForm p μ φ ψ y =
      ∑ a, ∑ c, ∑ d, φ a * φ' c * ψ d * (m x [c] * m y [a, d]) := by
    simp only [magnusLinearForm, magnusBilinearForm]
    rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by simp only [hm]; ring
  rw [e1, e2, e3]
  simp only [magnusCubicFunction]
  rw [sub_eq_iff_eq_add']
  change ∑ a, ∑ c, ∑ d, φ a * φ' c * ψ d * (m (x * y) [a, c, d] + m (x * y) [c, a, d] +
      if a = c then m (x * y) [a, d] else 0) = _
  simp only [hs, mul_add, Finset.sum_add_distrib]
  simp only [hm]
  ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
