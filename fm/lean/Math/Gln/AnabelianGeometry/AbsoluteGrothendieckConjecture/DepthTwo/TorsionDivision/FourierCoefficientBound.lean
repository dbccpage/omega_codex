import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.TorsionPointValues

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Filter Topology Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_fourierCoeff_quotientTermAtPoint_le {h k : ℕ} (i : Fin h) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (M : Fin h →₀ ℕ) (a : Fin h → ZMod (p ^ k)) :
    ‖((p : ℂ_[p]) ^ (k * h))⁻¹ *
        ∑ ζ ∈ Fintype.piFinset (fun _ : Fin h => nthRootsFinset (p ^ k) (1 : ℂ_[p])),
          quotientTermAtPoint p k i f M (fun m => ζ m - 1) * ∏ m, (ζ m ^ (a m).val)⁻¹‖ ≤
      (p : ℝ) ^ (h + 1) * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f := by
  classical
  have hρ := rho_radius_pos p k
  have hp0 : (0 : ℝ) ≤ p := by positivity
  set Q := (monomialDivQuotRem p (p ^ k) (M i)).1
  set L : ℕ → (Fin h →₀ ℕ) := fun l => Finsupp.update M i l
  have hL : ∀ l, ∀ m, m ≠ i → (L l) m = M m := fun l m hm => by
    simp [L, Finsupp.update_apply, hm]
  have hLi : ∀ l, (L l) i = l := fun l => by simp [L]
  have hA : ∀ x : Fin h → ℂ_[p], quotientTermAtPoint p k i f M x = ∑ l ∈ Finset.range (Q.natDegree + 1),
      (MvPowerSeries.coeff M f * Q.coeff l) * ∏ m, x m ^ (L l) m := by
    intro x
    unfold quotientTermAtPoint
    rw [eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [prod_pow_eq_mul_monomialEraseCoord p i (⇑(L l)) x, hLi l,
      monomialEraseCoord_congr p i (E' := ⇑M) (x' := x) (hL l) (fun _ _ => rfl)]
    ring
  simp only [hA, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hG : 0 ≤ polyradiusGaussNorm (fun _ => torsionPointRadius p k) f :=
    MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  have e := root_sum_prod_eq_mul_prod_root_sum p (n := k) (L l) (fun m => (a m).val) (MvPowerSeries.coeff M f * Q.coeff l)
  simp only [e]
  rw [norm_mul, norm_prod, norm_mul]
  have hQ : ‖Q.coeff l‖ * torsionPointRadius p k ^ l ≤ (p : ℝ) * torsionPointRadius p k ^ M i := (norm_coeff_monomialDivQuotRem_le p k (M i)).2 l
  have hpr : ∏ m, ((p : ℝ) * torsionPointRadius p k ^ (L l) m) =
      (p : ℝ) ^ h * (torsionPointRadius p k ^ l * ∏ m ∈ Finset.univ.erase i, torsionPointRadius p k ^ M m) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_pow_eq_mul_prod_erase i (⇑(L l)), hLi l]
    congr 2
    exact Finset.prod_congr rfl fun m hm => by rw [hL l m (Finset.mem_erase.1 hm).1]
  calc ‖MvPowerSeries.coeff M f‖ * ‖Q.coeff l‖ * ∏ m, ‖((p : ℂ_[p]) ^ k)⁻¹ *
        ∑ x ∈ nthRootsFinset (p ^ k) (1 : ℂ_[p]), (x - 1) ^ (L l) m * (x ^ (a m).val)⁻¹‖
      ≤ ‖MvPowerSeries.coeff M f‖ * ‖Q.coeff l‖ * ∏ m, ((p : ℝ) * torsionPointRadius p k ^ (L l) m) := by
        gcongr with m
        exact norm_root_sum_le_mul_levelRadius_pow p k _ _
    _ = (p : ℝ) ^ h * (‖MvPowerSeries.coeff M f‖ * (‖Q.coeff l‖ * torsionPointRadius p k ^ l) *
          ∏ m ∈ Finset.univ.erase i, torsionPointRadius p k ^ M m) := by rw [hpr]; ring
    _ ≤ (p : ℝ) ^ h * (‖MvPowerSeries.coeff M f‖ * ((p : ℝ) * torsionPointRadius p k ^ M i) *
          ∏ m ∈ Finset.univ.erase i, torsionPointRadius p k ^ M m) := by gcongr
    _ = (p : ℝ) ^ (h + 1) * (‖MvPowerSeries.coeff M f‖ * ∏ m, torsionPointRadius p k ^ M m) := by
        rw [prod_pow_eq_mul_prod_erase i (⇑M)]; ring
    _ ≤ _ := by gcongr; exact norm_coeff_mul_prod_le_gaussNorm p hf M

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
