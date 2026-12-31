import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top

theorem magnusIdentityThree_holds (p : ℕ) [Fact p.Prime] : CoordCombinationVanishesOnCube₂ p := by
  intro V _ _ R b μ hμ d
  obtain ⟨hc, h0, hm, -⟩ := hμ
  have h1 : ∀ u v : V, ∀ a, μ (u * v) [a] = μ u [a] + μ v [a] := by
    intro u v a
    rw [hm]
    simp [wordSeriesMul, Finset.sum_range_succ, h0]
    ring
  have h2 : ∀ u v : V, ∀ a b, μ (u * v) [a, b] = μ u [a, b] + μ u [a] * μ v [b] + μ v [a, b] := by
    intro u v a b
    rw [hm]
    simp [wordSeriesMul, Finset.sum_range_succ, h0]
    ring
  have z1 : ∀ a, μ 1 [a] = 0 := by
    intro a
    have := h1 1 1 a
    rw [mul_one] at this
    linear_combination -this
  have z2 : ∀ a b, μ 1 [a, b] = 0 := by
    intro a b
    have := h2 1 1 a b
    rw [mul_one, z1 a, zero_mul, add_zero] at this
    linear_combination -this
  have key : ∀ (w : nonemptyWordLe R 2) (u v x : V),
      μ (u * v * x) w.1 - μ (u * v) w.1 - μ (u * x) w.1 - μ (v * x) w.1 + μ u w.1 + μ v w.1 +
        μ x w.1 = 0 := by
    rintro ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩, hl1, hl2⟩ u v x
    · simp at hl1
    · simp only
      rw [h1 (u * v) x, h1 u v, h1 u x, h1 v x]
      ring
    · simp only
      rw [h2 (u * v) x, h2 u v, h1 u v, h2 u x, h2 v x]
      ring
    · simp at hl2
  have zero : ∀ w : nonemptyWordLe R 2, μ 1 w.1 = 0 := by
    rintro ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩, hl1, hl2⟩
    · simp at hl1
    · exact z1 a
    · exact z2 a b
    · simp at hl2
  refine ⟨?_, ?_, fun u v x => ?_⟩
  · refine continuous_finsetSum _ fun w _ => continuous_const.mul ?_
    exact (rankOneBaseCp p).ι_cont.comp (hc w.1)
  · simp [magnusCoordCombination, zero]
  · have e : magnusCoordCombination p μ d (u * v * x) - magnusCoordCombination p μ d (u * v) - magnusCoordCombination p μ d (u * x) -
        magnusCoordCombination p μ d (v * x) + magnusCoordCombination p μ d u + magnusCoordCombination p μ d v + magnusCoordCombination p μ d x =
        ∑ w, d w * padicIntToComplexPadic p (μ (u * v * x) w.1 - μ (u * v) w.1 - μ (u * x) w.1 -
          μ (v * x) w.1 + μ u w.1 + μ v w.1 + μ x w.1) := by
      simp only [magnusCoordCombination, padicIntToComplexPadic, map_sub, map_add, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    rw [e]
    simp [key]

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
