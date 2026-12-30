import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeTwoSpanning
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Finset

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem exists_eq_magnusCoordCombination_of_isPoly2 {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (hF1 : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} (hb : IsFreeProPBasis p ⊤ R b)
    (μ : V → List (Fin R) → ℤ_[p]) (hμ : IsMagnusSeries₂ p b μ) (f : V → ℂ_[p]) (hf : vanishesOnAugmentationCube p f) :
    ∃ d, f = magnusCoordCombination p μ d := by
  obtain ⟨hc, h0, hm, hg⟩ := hμ
  obtain ⟨hfc, hf1, hf3⟩ := hf
  have h1 : ∀ u v : V, ∀ a, μ (u * v) [a] = μ u [a] + μ v [a] := by
    intro u v a
    rw [hm]
    simp [wordSeriesMul, Finset.sum_range_succ, h0]
    ring
  have h2 : ∀ u v : V, ∀ a c, μ (u * v) [a, c] = μ u [a, c] + μ u [a] * μ v [c] + μ v [a, c] := by
    intro u v a c
    rw [hm]
    simp [wordSeriesMul, Finset.sum_range_succ, h0]
    ring
  have vm1 : ∀ k a, padicIntToComplexPadic p (μ (b k : V) [a]) = if a = k then 1 else 0 := by
    intro k a
    rw [hg]
    by_cases hak : a = k
    · subst hak; simp [wordSeriesOnePlusX]
    · simp [wordSeriesOnePlusX, hak]
  have vm2 : ∀ k a c, padicIntToComplexPadic p (μ (b k : V) [a, c]) = 0 := by
    intro k a c
    rw [hg]
    simp [wordSeriesOnePlusX]
  have cm : ∀ w, Continuous fun v => padicIntToComplexPadic p (μ v w) := fun w => (rankOneBaseCp p).ι_cont.comp (hc w)
  have am1 : ∀ a u v, padicIntToComplexPadic p (μ (u * v) [a]) = padicIntToComplexPadic p (μ u [a]) + padicIntToComplexPadic p (μ v [a]) := by
    intro a u v
    simp only [padicIntToComplexPadic, h1, map_add]
  have am2 : ∀ a c u v, padicIntToComplexPadic p (μ (u * v) [a, c]) = padicIntToComplexPadic p (μ u [a, c]) +
      padicIntToComplexPadic p (μ u [a]) * padicIntToComplexPadic p (μ v [c]) + padicIntToComplexPadic p (μ v [a, c]) := by
    intro a c u v
    simp only [padicIntToComplexPadic, h2, map_add, map_mul]
  let B : V → V → ℂ_[p] := fun u v => f (u * v) - f u - f v
  have BL : ∀ u v w, B u (v * w) = B u v + B u w := by
    intro u v w
    have := hf3 u v w
    simp only [B]
    rw [mul_assoc] at this
    linear_combination this
  have BR : ∀ u v w, B (u * v) w = B u w + B v w := by
    intro u v w
    have := hf3 u v w
    simp only [B]
    linear_combination this
  have cBL : ∀ u, Continuous fun v => B u v := fun u =>
    ((hfc.comp (continuous_const_mul u)).sub continuous_const).sub hfc
  have cBR : ∀ v, Continuous fun u => B u v := fun v =>
    ((hfc.comp (continuous_mul_const v)).sub hfc).sub continuous_const
  let bb : Fin R → V := fun i => (b i : V)
  let cc : Fin R → Fin R → ℂ_[p] := fun a c => B (bb a) (bb c)
  have step1 : ∀ j u, B u (bb j) = ∑ a, cc a j * padicIntToComplexPadic p (μ u [a]) := by
    intro j u
    have := additive_eq_zero_of_vanish_on_free_basis p hF1 hb (fun u => B u (bb j) - ∑ a, cc a j * padicIntToComplexPadic p (μ u [a]))
      ((cBR _).sub (continuous_finsetSum _ fun a _ => continuous_const.mul (cm [a])))
      (fun u v => by
        simp only [BR, am1, mul_add, sum_add_distrib]
        ring)
      (fun i => by
        simp only [vm1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, cc, bb]
        ring) u
    linear_combination this
  have step2 : ∀ u v, B u v = ∑ a, ∑ c, cc a c * padicIntToComplexPadic p (μ u [a]) * padicIntToComplexPadic p (μ v [c]) := by
    intro u v
    have := additive_eq_zero_of_vanish_on_free_basis p hF1 hb (fun v => B u v - ∑ c, B u (bb c) * padicIntToComplexPadic p (μ v [c]))
      ((cBL _).sub (continuous_finsetSum _ fun a _ => continuous_const.mul (cm [a])))
      (fun v w => by
        simp only [BL, am1, mul_add, sum_add_distrib]
        ring)
      (fun i => by
        simp only [vm1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, bb]
        ring) v
    have e : B u v = ∑ c, B u (bb c) * padicIntToComplexPadic p (μ v [c]) := by linear_combination this
    rw [e, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [step1, sum_mul]
  let E : V → ℂ_[p] := fun v => f v - ∑ a, ∑ c, cc a c * padicIntToComplexPadic p (μ v [a, c])
  have Eadd : ∀ u v, E (u * v) = E u + E v := by
    intro u v
    have hB := step2 u v
    simp only [B] at hB
    simp only [E, am2, mul_add, sum_add_distrib, ← mul_assoc]
    linear_combination hB
  have key : ∀ v, f v = ∑ a, f (bb a) * padicIntToComplexPadic p (μ v [a]) +
      ∑ a, ∑ c, cc a c * padicIntToComplexPadic p (μ v [a, c]) := by
    intro v
    have := additive_eq_zero_of_vanish_on_free_basis p hF1 hb (fun v => E v - ∑ a, f (bb a) * padicIntToComplexPadic p (μ v [a]))
      (((hfc.sub (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
        continuous_const.mul (cm [a, c])))).sub
        (continuous_finsetSum _ fun a _ => continuous_const.mul (cm [a])))
      (fun u v => by
        simp only [Eadd, am1, mul_add, sum_add_distrib]
        ring)
      (fun i => by
        simp only [E, vm1, vm2, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
          sum_const_zero, bb]
        ring) v
    simp only [E] at this
    linear_combination this
  let D : Fin R ⊕ (Fin R × Fin R) → ℂ_[p] :=
    Sum.elim (fun a => f (bb a)) fun x => cc x.1 x.2
  refine ⟨fun w => D (wordToSumLetters w), ?_⟩
  funext v
  have e2 : magnusCoordCombination p μ (fun w => D (wordToSumLetters w)) v = ∑ a, f (bb a) * padicIntToComplexPadic p (μ v [a]) +
      ∑ a, ∑ c, cc a c * padicIntToComplexPadic p (μ v [a, c]) := by
    unfold magnusCoordCombination
    rw [← (sumLettersEquivWord R).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  rw [e2, key]


theorem magnusIdentityTwo_of_surfaceGeneratorsFreeBasis (hF : SurfaceGeneratorsFreeBasis p) : VanishingOnCubeIsCoordCombination p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hP μ hμ f hf
  exact exists_eq_magnusCoordCombination_of_isPoly2 p hP.2.2.1 (hF H0 V ρ g m α β x e hP) μ hμ f hf

theorem magnusIdentityTwo_holds : VanishingOnCubeIsCoordCombination p := magnusIdentityTwo_of_surfaceGeneratorsFreeBasis p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis p)

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
