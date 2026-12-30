import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DivisionBounds

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

open Polynomial in
theorem tsum_coeff_mul_remainder_eq_zero {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (hvan : ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) (i : Fin h)
    {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) :
    ∀ l < p ^ k, ∑' M : Fin h →₀ ℕ,
      MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).2.coeff l * monomialEraseCoord p i M z) = 0 := by
  classical
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  set S : ℕ → ℂ_[p] := fun l => ∑' M : Fin h →₀ ℕ,
      MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).2.coeff l * monomialEraseCoord p i M z)
  set P : ℂ_[p][X] := ∑ l : Fin (p ^ k), C (S l) * X ^ (l : ℕ)
  have hroot : ∀ ζ ∈ nthRootsFinset (p ^ k) (1 : ℂ_[p]), P.eval (ζ - 1) = 0 := by
    intro ζ hζ
    have hζ1 : ζ ^ (p ^ k) = 1 := (mem_nthRootsFinset hN 1).1 hζ
    set y := Function.update z i (ζ - 1)
    have hy : isLevelTorsionPoint p k y := fun m => by
      by_cases hm : m = i
      · subst hm; simp [y, hζ1]
      · simp only [y, Function.update_of_ne hm]; exact hz m
    have hyn : ∀ m, ‖y m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hy m)
    have h0 := hvan y hy
    unfold evalCpPowerSeries at h0
    have ht : (1 + (ζ - 1)) ^ (p ^ k) = 1 := by rw [add_sub_cancel]; exact hζ1
    have hterm : ∀ M : Fin h →₀ ℕ, MvPowerSeries.coeff M f * ∏ m, y m ^ M m =
        ∑ l ∈ Finset.range (p ^ k), (ζ - 1) ^ l *
          (MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).2.coeff l * monomialEraseCoord p i M z)) := by
      intro M
      rw [prod_pow_eq_mul_monomialEraseCoord p i M y, show y i = ζ - 1 by simp [y], pow_eq_eval_monomialDivQuotRem_snd p ht (M i),
        eval_eq_sum_range' (R_natDeg p k (M i)),
        monomialEraseCoord_congr p i (E' := M) (x' := z) (fun _ _ => rfl)
          (fun m hm => by simp [y, Function.update_of_ne hm]),
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [hterm] at h0
    have h1 : (∑' M : Fin h →₀ ℕ, ∑ l ∈ Finset.range (p ^ k), (ζ - 1) ^ l *
        (MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).2.coeff l * monomialEraseCoord p i M z))) =
        ∑ l ∈ Finset.range (p ^ k), ∑' M : Fin h →₀ ℕ, (ζ - 1) ^ l *
        (MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).2.coeff l * monomialEraseCoord p i M z)) :=
      Summable.tsum_finsetSum fun l _ => (summable_coeff_mul_remainder p hf i hzn l).mul_left _
    rw [h1] at h0
    rw [← h0]
    simp only [tsum_mul_left]
    rw [eval_finsetSum]
    have e := Finset.sum_range (n := p ^ k) (fun l => eval (ζ - 1) (C (S l) * X ^ l))
    rw [← e]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hcard : ((nthRootsFinset (p ^ k) (1 : ℂ_[p])).image (· - 1)).card = p ^ k := by
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
    rw [Finset.card_image_of_injective _ (sub_left_injective), hω.card_nthRootsFinset]
  have hP : P = 0 := by
    by_contra hP0
    refine hP0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      ((nthRootsFinset (p ^ k) (1 : ℂ_[p])).image (· - 1)) ?_ ?_)
    · intro t ht
      obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 ht
      exact hroot ζ hζ
    · rw [hcard, natDegree_lt_iff_degree_lt hP0]
      exact degree_sum_fin_lt _
  intro l hl
  have hc := congrArg (fun Q => Q.coeff l) hP
  simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single (⟨l, hl⟩ : Fin (p ^ k)) (fun b _ hb => by
      rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)] at hc
  simpa using hc

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
