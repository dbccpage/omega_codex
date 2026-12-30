import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.Evaluation

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization

variable {p : ℕ} [hp : Fact p.Prime]

theorem lev_finite₂ (h k : ℕ) : (Lev p h k).Finite := by
  refine (Set.Finite.pi' (t := fun _ : Fin h => ((Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p]) : Finset ℂ_[p]) :
    Set ℂ_[p])) fun _ => Finset.finite_toSet _).subset fun ζ hζ i => ?_
  exact Finset.mem_coe.mpr ((Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos k) _).mpr (hζ i))

theorem zero_cnt {h : ℕ} {D : padicIntMvPowerSeries p h} (hD : D ≠ 0) : ∃ N : ℕ, ∀ k : ℕ,
    Set.ncard {ζ | ζ ∈ Lev p h k ∧ ev p ζ D = 0} * p ^ k ≤ N * p ^ (k * h) := by
  obtain ⟨m0, h0, hm⟩ := (AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros.torsionZerosProportionBound_prime p).2 ⊥ (Fin h →₀ ℕ) (fun m => (rankOneBaseCp p).ι (coeff m D))
    inferInstance (fun m => ⟨IntermediateField.mem_bot.mpr ⟨(coeff m D : ℤ_[p]), rfl⟩, by
      rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]; exact PadicInt.norm_le_one _⟩) (by
      intro h0
      apply hD
      ext m
      have h1 : (rankOneBaseCp p).ι (coeff m D) = 0 := congrFun h0 m
      have h2 := congrArg norm h1
      rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_zero, norm_eq_zero] at h2
      rw [h2, map_zero])
  obtain ⟨N, hN⟩ := (AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros.torsionZerosProportionBound_prime p).1 h _ m0 h0 hm
  refine ⟨N, fun k => le_trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard ?_
    ((lev_finite₂ h k).subset fun ζ hζ => hζ.1))) (hN k)⟩
  rintro ζ ⟨hζ, hz⟩
  refine ⟨hζ, ?_⟩
  obtain ⟨x, hx0, hx1, hzx⟩ := AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.tay_rad (fun i => ζ i - 1) (IntegralLogarithm₃.tors_norm hζ)
  have hs := AbsoluteGrothendieck.MultivariableSenOperator.J.summable_taylorCoeffAt_terms hx0 hzx
    (AbsoluteGrothendieck.MultivariableSenOperator.J.mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hx0 hx1 (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.polydisc_tay_int D)) 0
  simp only [coeff_map, Finsupp.coe_zero, Pi.zero_apply, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero] at hs
  have h3 := hs.hasSum
  have h4 : ∑' J : Fin h →₀ ℕ, (rankOneBaseCp p).ι (coeff J D) * ∏ i, (ζ i - 1) ^ J i = 0 := hz
  rwa [h4] at h3

theorem cnt_fib {h : ℕ} (k : ℕ) {W : Polynomial (padicIntMvPowerSeries p h)} (hW : W.Monic) (D : padicIntMvPowerSeries p h) :
    Set.ncard {ζ | ζ ∈ Lev p (h + 1) k ∧
      ev p ζ ((finSuccEquiv ℤ_[p] h).symm (W : PowerSeries (padicIntMvPowerSeries p h))) = 0 ∧
      ev p ζ ((finSuccEquiv ℤ_[p] h).symm (PowerSeries.C D)) = 0} ≤
      W.natDegree * Set.ncard {ζ | ζ ∈ Lev p h k ∧ ev p ζ D = 0} := by
  classical
  rw [Set.ncard_eq_toFinset_card _ ((lev_finite₂ (h + 1) k).subset fun ζ hζ => hζ.1),
    Set.ncard_eq_toFinset_card _ ((lev_finite₂ h k).subset fun ζ hζ => hζ.1)]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun ζ i => ζ (Fin.succ i)) ?_ _ ?_
  · intro ζ hζ
    rw [Set.Finite.mem_toFinset] at hζ ⊢
    exact ⟨fun i => hζ.1 _, by rw [← ev_finSuccEquiv_symm_C hζ.1]; exact hζ.2.2⟩
  · intro η hη
    rw [Set.Finite.mem_toFinset] at hη
    obtain ⟨E, hE, -, -⟩ := ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) h).2.2 k η hη.1).1
    refine le_trans (Finset.card_le_card_of_injOn (t := (W.map E).roots.toFinset) (fun ζ => ζ 0 - 1) ?_ ?_)
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
    · intro ζ hζ
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hζ
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hW.map E).ne_zero, Polynomial.IsRoot,
        ← ev_finSuccEquiv_symm_polynomial hζ.1.1 E (fun f => by rw [hE, ← hζ.2])]
      exact hζ.1.2.1
    · intro ζ hζ ξ hξ he
      rw [Finset.mem_coe, Finset.mem_filter] at hζ hξ
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact sub_left_injective he
      · exact congrFun (hζ.2.trans hξ.2.symm) j

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
