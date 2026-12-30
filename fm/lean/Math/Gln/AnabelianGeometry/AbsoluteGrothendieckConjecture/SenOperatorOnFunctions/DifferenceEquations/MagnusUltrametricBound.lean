import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem int_mu_right (hμ : IsMagnusSeries₂ p b μ) (v : V) (r r' : Fin R) (s : List (Fin R)) :
    μ (v * (b r : V)) (s ++ [r']) = μ v (s ++ [r']) + if r' = r then μ v s else 0 := by
  rw [hμ.2.2.1, hμ.2.2.2, wordSeriesMul]
  have hl : (s ++ [r']).length = s.length + 1 := by simp
  rw [hl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
  · have h1 : (s ++ [r']).take (s.length + 1) = s ++ [r'] := List.take_of_length_le (by simp)
    have h2 : (s ++ [r']).drop (s.length + 1) = [] := by simp
    have h3 : (s ++ [r']).take s.length = s := by simp
    have h4 : (s ++ [r']).drop s.length = [r'] := by simp
    rw [h1, h2, h3, h4]
    by_cases h : r' = r <;> simp [wordSeriesOnePlusX, h] <;> ring
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hd : 2 ≤ ((s ++ [r']).drop i).length := by simp; omega
    have : ¬ ((s ++ [r']).drop i = [] ∨ (s ++ [r']).drop i = [r]) := by
      rintro (h | h) <;> rw [h] at hd <;> simp at hd
    rw [show (wordSeriesOnePlusX r ((s ++ [r']).drop i) : ℤ_[p]) = 0 from if_neg this, mul_zero]

def int_H (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]) (u : Fin R → V → ℂ_[p])
    (j : ℕ) : V → ℂ_[p] := fun v =>
  ∑ r', ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) (u r') * padicIntToComplexPadic p (μ v (s.1 ++ [r']))

theorem int_H_cont (hμ : IsMagnusSeries₂ p b μ) (u : Fin R → V → ℂ_[p]) (j : ℕ) :
    Continuous (int_H p b μ u j) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (hμ.1 _))

theorem int_H_step (hμ : IsMagnusSeries₂ p b μ) (u : Fin R → V → ℂ_[p]) (j : ℕ)
    (hexp : ∀ r v, u r v = ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) (u r) * padicIntToComplexPadic p (μ v s.1))
    (r : Fin R) (v : V) : int_H p b μ u j (v * (b r : V)) - int_H p b μ u j v = u r v := by
  simp only [int_H]
  rw [← Finset.sum_sub_distrib]
  have e : ∀ r', (∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) (u r') *
        padicIntToComplexPadic p (μ (v * (b r : V)) (s.1 ++ [r']))) -
      ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) (u r') * padicIntToComplexPadic p (μ v (s.1 ++ [r'])) =
      if r' = r then ∑ s : W0 R j, dif (s.1.map fun r => (b r : V)) (u r') * padicIntToComplexPadic p (μ v s.1)
      else 0 := by
    intro r'
    rw [← Finset.sum_sub_distrib]
    split_ifs with h
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [int_mu_right p hμ, if_pos h]; simp only [padicIntToComplexPadic, map_add]; ring
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [int_mu_right p hμ, if_neg h, add_zero, sub_self]
  rw [Finset.sum_congr rfl fun r' _ => e r', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  exact (hexp r v).symm

theorem int_bound (h0 : V → ℂ_[p]) (u : Fin R → V → ℂ_[p]) (hc : Continuous h0) (h1 : h0 1 = 0)
    (hs : ∀ r v, h0 (v * (b r : V)) - h0 v = u r v)
    (hden : ∀ K : Set V, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, v * (b r : V) ∈ K) → K = Set.univ)
    (C : ℝ) (hC : 0 ≤ C) (hu : ∀ r v, ‖u r v‖ ≤ C) (v : V) : ‖h0 v‖ ≤ C := by
  have hK := hden {v | ‖h0 v‖ ≤ C} (isClosed_le (continuous_norm.comp hc) continuous_const)
    (by simp [h1, hC]) (fun w hw r => by
      have e : h0 (w * (b r : V)) = h0 w + u r w := by rw [← hs r w]; ring
      simp only [Set.mem_setOf_eq] at hw ⊢
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw (hu r w)))
  have : v ∈ {v | ‖h0 v‖ ≤ C} := by rw [hK]; trivial
  exact this

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
