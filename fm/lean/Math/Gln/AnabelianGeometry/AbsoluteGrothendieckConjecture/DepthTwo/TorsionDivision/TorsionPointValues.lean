import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.RemainderVanishing

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Filter Topology Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def quotientTermAtPoint {h : ℕ} (k : ℕ) (i : Fin h) (f : MvPowerSeries (Fin h) ℂ_[p]) (M : Fin h →₀ ℕ)
    (x : Fin h → ℂ_[p]) : ℂ_[p] :=
  MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).1.eval (x i) * monomialEraseCoord p i M x)

theorem quotientTermAtPoint_norm {h k : ℕ} (i : Fin h) (f : MvPowerSeries (Fin h) ℂ_[p]) (M : Fin h →₀ ℕ)
    {x : Fin h → ℂ_[p]} (hx : ∀ m, ‖x m‖ ≤ torsionPointRadius p k) :
    ‖quotientTermAtPoint p k i f M x‖ ≤ p * (‖MvPowerSeries.coeff M f‖ * ∏ m, torsionPointRadius p k ^ M m) := by
  have hρ := rho_radius_pos p k
  unfold quotientTermAtPoint
  rw [norm_mul, norm_mul, prod_pow_eq_mul_prod_erase i (⇑M)]
  have hQ := norm_polynomial_eval_le_of_coeff_bound p (hx i) (by positivity) ((norm_coeff_monomialDivQuotRem_le p k (M i)).2)
  calc _ ≤ ‖MvPowerSeries.coeff M f‖ * (((p : ℝ) * torsionPointRadius p k ^ M i) *
        ∏ m ∈ Finset.univ.erase i, torsionPointRadius p k ^ M m) := by
        gcongr
        exact monomialEraseCoord_norm p i M hx
    _ = _ := by ring

theorem derivR_eval (k j : ℕ) (t : ℂ_[p]) :
    (derivative (monomialDivQuotRem p (p ^ k) j).2).eval t = ∑ l ∈ Finset.range (p ^ k),
      (monomialDivQuotRem p (p ^ k) j).2.coeff l * ((l : ℂ_[p]) * t ^ (l - 1)) := by
  conv_lhs => rw [as_sum_range' _ _ (R_natDeg p k j)]
  rw [map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [derivative_monomial, eval_monomial]
  ring

theorem evalCpPowerSeries_invariantDerivation_torsion {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (hvan : ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) (i : Fin h)
    {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) :
    evalCpPowerSeries p z (invariantDerivationPadicComplex p i f) =
      ((p ^ k : ℕ) : ℂ_[p]) * ∑' M : Fin h →₀ ℕ, quotientTermAtPoint p k i f M z := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hρ := rho_radius_pos p k
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  set R : ℕ → ℂ_[p][X] := fun j => (monomialDivQuotRem p (p ^ k) j).2
  set E : (Fin h →₀ ℕ) → ℂ_[p] := fun M => ∑ l ∈ Finset.range (p ^ k),
      ((1 + z i) * ((l : ℂ_[p]) * z i ^ (l - 1))) *
        (MvPowerSeries.coeff M f * ((R (M i)).coeff l * monomialEraseCoord p i M z))
  have hD : ∀ M : Fin h →₀ ℕ, MvPowerSeries.coeff M f * ((1 + z i) * ((M i : ℂ_[p]) *
      ∏ m, z m ^ (M - Finsupp.single i 1 : Fin h →₀ ℕ) m)) =
      ((p ^ k : ℕ) : ℂ_[p]) * quotientTermAtPoint p k i f M z + E M := by
    intro M
    have hw : monomialEraseCoord p i (⇑(M - Finsupp.single i 1 : Fin h →₀ ℕ)) z = monomialEraseCoord p i M z :=
      monomialEraseCoord_congr p i (fun m hm => by simp [Ne.symm hm]) (fun _ _ => rfl)
    rw [prod_pow_eq_mul_monomialEraseCoord p i, hw, show (M - Finsupp.single i 1 : Fin h →₀ ℕ) i = M i - 1 by simp]
    have hm := invariantDerivationPadicComplex_mono p hN (hz i) (M i)
    have hE : E M = MvPowerSeries.coeff M f * ((1 + z i) * (derivative (R (M i))).eval (z i) *
        monomialEraseCoord p i M z) := by
      simp only [E]
      rw [show R (M i) = (monomialDivQuotRem p (p ^ k) (M i)).2 from rfl, derivR_eval, Finset.mul_sum,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hE, quotientTermAtPoint]
    linear_combination (MvPowerSeries.coeff M f * monomialEraseCoord p i M z) * hm
  have hsA : Summable fun M => quotientTermAtPoint p k i f M z :=
    summable_of_norm_le_tateAlgebra_coeff p p hf fun M => quotientTermAtPoint_norm p i f M hzn
  have hsl : ∀ l ∈ Finset.range (p ^ k), Summable fun M : Fin h →₀ ℕ =>
      ((1 + z i) * ((l : ℂ_[p]) * z i ^ (l - 1))) *
        (MvPowerSeries.coeff M f * ((R (M i)).coeff l * monomialEraseCoord p i M z)) :=
    fun l _ => (summable_coeff_mul_remainder p hf i hzn l).mul_left _
  have hsE : Summable E := summable_sum hsl
  have hE0 : ∑' M, E M = 0 := by
    simp only [E]
    rw [Summable.tsum_finsetSum hsl]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [tsum_mul_left, tsum_coeff_mul_remainder_eq_zero p hf hvan i hz l (Finset.mem_range.1 hl), mul_zero]
  rw [eval_invariantDerivation_eq_tsum p hρ i hf hzn]
  simp only [hD]
  rw [(hsA.mul_left _).tsum_add hsE, hE0, add_zero, tsum_mul_left]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
