import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem d0_chart : ForallCurveWithGoodReduction fun p _ _ _ _ _ v D L x => x ≠ 0 ∧ ∀ y, y = x ∨ y = x⁻¹ → dsC v D L y ∧ ∀ W, IsSpecialFibrePoint₂ p v W → y ∈ W → dsW v D L y W := by
  intro p _ F _ _ v D L p2 hv hc g x gn ga dx gd
  have rd := gd.1.1
  have x1 : v x = 1 := by simpa using abv_sub_algebraMap_eq_one hv hc rd 0 (by simp)
  have x0 : x ≠ 0 := fun o => by simp [o] at x1
  refine ⟨x0, fun y hy => ?_⟩
  have sm : IsSmoothWithCoordinate v D L y := by
    rcases hy with rfl | rfl
    · exact gd.1
    refine ((s0_holds p _ v D _ p2 hv hc x gd.1).2 _ (inv_mem rd.1)).2.2 ⟨inv_mem rd.1, by simp [x1], fun b hb => not_lt.1 fun o => ?_⟩
    have e : v (x * b ^ p - 1) < 1 := by rwa [← mul_inv_cancel₀ x0, ← mul_sub, map_mul, x1, one_mul, v.map_sub]
    have e1 := abv_eq_one_of_abv_sub_one_lt_one hv e
    rw [map_mul, x1, one_mul] at e1
    have b0 : b ^ p ≠ 0 := fun o => by simp [o] at e1
    refine (rd.2.2 _ (inv_mem hb)).not_gt ?_
    rwa [inv_pow, ← one_div, sub_div' b0, map_div₀, e1, div_one]
  have tr := transcendental_chart_coordinate hv hc sm.1
  have fd : ∀ h : (Qb p)⟮y⟯ ≤ L, FiniteDimensional (Qb p)⟮y⟯ (extendScalars h) := fun h => by
    have := CurveTowers.S.finiteDimensional_adjoin_transcendental_of_genus gn (t := ⟨y, sm.1.1⟩) fun o => tr (o.algHom L.val)
    refine Module.finite_of_finrank_pos ?_
    have e := relfinrank_map_map (Qb p)⟮(⟨y, sm.1.1⟩ : L)⟯ ⊤ L.val
    rw [relfinrank_top_right, show map L.val _ = (Qb p)⟮y⟯ from lift_adjoin_simple _ L ⟨y, sm.1.1⟩, show map L.val ⊤ = L from lift_top _ L] at e
    rw [← relfinrank_eq_finrank_of_le h, e]
    exact Module.finrank_pos
  have C : dsC v D L y := ⟨hv, hc, sm, gd.2.1 y hy, fd, by
    have le := adjoin_simple_le_iff.2 sm.1.1
    have : Algebra.IsAlgebraic (extendScalars le) F := ga.to_normal.toIsAlgebraic
    have := fd le
    exact Algebra.IsAlgebraic.trans _ (extendScalars le) _⟩
  exact ⟨C, fun W pt h => ⟨C, pt, h, fun a ha hw => (gd.2.2 W pt a ha hw).imp fun b o => ⟨(chartLocalRing_eq_Lr x0 rd.1 h hy).ge o.1, o.2⟩⟩⟩
theorem d0_holds : D0 := by
  intro p _ F _ _ v D L p2 hv hc g x gn ga dx gd
  obtain ⟨x0, ch⟩ := d0_chart p F v D L p2 hv hc g x gn ga dx gd
  have xL := gd.1.1.1
  have sz : ∀ y W V, y = x ∨ y = x⁻¹ → dsW v D L y W → IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing L y W, a ∈ V) → PlaceLiesInResidueDisc L x W V := fun y W V e H pl hV => ⟨pl, fun a ha => by
    rw [← chartLocalRing_eq_Lr x0 xL H.hy e] at ha
    exact (H.sz pl hV ha).imp fun c o => ⟨o, (H.loc pl hV ha o).2⟩⟩
  refine ⟨fun V pl => ?_, fun W pt s₀ u₀ => ?_⟩
  · obtain ⟨y, e, γ, hγ⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ ∃ γ : unitBallValuationSubring₂ p, V.valuation (y - algebraMap _ _ γ) < 1 := by
      by_cases h : x ∈ V
      · obtain ⟨γ, hγ⟩ := exists_value_of_Pl_of_isAlgebraic (ch x (.inl rfl)).1.alg pl h
        by_cases o : γ ∈ unitBallValuationSubring₂ p
        · exact ⟨x, .inl rfl, ⟨γ, o⟩, hγ⟩
        have g1 := valuation_algebraMap_eq_one_of_Pl pl (c := γ) fun e => o (e ▸ zero_mem _)
        refine ⟨_, .inr rfl, ⟨_, ((unitBallValuationSubring₂ p).mem_or_inv_mem γ).resolve_left o⟩, ?_⟩
        show V.valuation (_ - algebraMap _ _ γ⁻¹) < 1
        rwa [map_inv₀, inv_sub_inv x0 (ne_zero_of_valuation_eq_one₂ g1), map_div₀, map_mul, V.valuation.map_eq_of_sub_lt (hγ.trans_eq g1.symm), g1, mul_one, div_one, Valuation.map_sub_swap]
      · exact ⟨_, .inr rfl, 0, by rw [map_zero, sub_zero, valuation_lt_one_iff_eq_zero_or_inv_notMem, inv_inv]; exact .inr h⟩
    obtain ⟨W, pt, hy, hV⟩ := (ch y e).1.pnt pl γ hγ
    exact ⟨W, pt, sz y W V e ((ch y e).2 W pt hy) pl hV⟩
  obtain ⟨y, e, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have H := (ch y e).2 W pt hy
  obtain ⟨s, hs, ss⟩ := H.nor s₀ u₀.1 ((W.valuation_le_one_iff _).1 u₀.2.1.le)
  rw [v.map_sub] at ss
  have hu : IsParameterAt L W s := ⟨mem_field_of_mem_chartLocalRing hs, by rw [W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt ss (H.un1 u₀))]; exact u₀.2⟩
  have pc : ∀ c : Qb p, ‖c‖ < 1 → ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ (∀ a ∈ chartLocalRing L y W, a ∈ V) ∧ V.valuation (s - algebraMap _ F c) < 1 := fun c c1 =>
    H.exists_place_containing_chartLocalRing (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.un1 (H.unc hu c1)) (H.unc hu c1).2.1
  obtain ⟨φ, r⟩ := H.ser ⟨s, hs⟩ hu
  refine ⟨(chartLocalRing L y W).toSubring, ⟨s, hs⟩, φ, chartLocalRing_eq_Lr x0 xL hy e, ss, by simpa using r 0 1, fun a => ⟨fun c o => ?_, H.isGreatest_norm_coeff_chartLocalRing _ hu φ r a, H.finiteDimensional_adjoin_coeff _ hu φ r a, ⟨_, (H.dv hs hu).2 a a.2⟩, ?_, ?_⟩,
    fun c c1 => ?_, fun a aL a1 aV => ?_, fun V c z hc => ?_⟩
  · have := r ⟨c, mem_unitBallValuationSubring_iff.2 (hc c ▸ o ▸ H.v1 a.2)⟩ 0
    rw [mul_zero, add_zero, map_zero, mul_zero, add_zero] at this
    exact (congrArg φ (Subtype.ext o)).trans this
  · exact (mul_comm _ _).trans (mul_inv_cancel_left₀ (H.dv hs hu).1 _)
  · ext n
    exact (H.der _ hu φ r n a).trans (PowerSeries.coeff_derivative _ _).symm
  · obtain ⟨V, pl, hV, h⟩ := pc c c1
    exact ⟨V, sz y W V e H pl hV, h⟩
  · obtain ⟨q, hq, h⟩ := H.den aL a1
    refine H.fac hs hu (fun q => q * a ∈ chartLocalRing L y W → a ∈ chartLocalRing L y W) (fun u u1 u2 k => ?_) (fun b hb c c1 ih k => ih ?_) (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hq)) (H.vD hq) (mem_chartLocalRing_of_mem_dsB h)
    · have := mul_mem (inv_mem_chartLocalRing u1 u2) k
      rwa [inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one₂ u2)] at this
    obtain ⟨V, pl, hV, h⟩ := pc c c1
    obtain ⟨d, t, ht, o⟩ := H.star (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.unc hu c1) k
    change _ = algebraMap _ F d.1 + (s - algebraMap _ F c) * t at o
    rw [mul_assoc] at o
    have : d.1 = 0 := value_unique_of_Pl pl (a := (s - algebraMap _ F c) * (b * a)) (by rw [o, add_sub_cancel_left]; exact valuation_mul_lt_one_of_lt_one_of_mem h (hV t ht))
      (by rw [map_zero, sub_zero]; exact valuation_mul_lt_one_of_lt_one_of_mem h (mul_mem (hV b hb) (aV V (sz y W V e H pl hV))))
    rw [this, map_zero, zero_add] at o
    exact mul_left_cancel₀ (fun o => by simpa [o] using H.un1 (H.unc hu c1)) o ▸ ht
  have hV : ∀ a ∈ chartLocalRing L y W, a ∈ V := fun a ha => let ⟨_, h, _⟩ := z.2 a ((chartLocalRing_eq_Lr x0 xL hy e).le ha); mem_of_valuation_sub_algebraMap_lt_one z.1 h
  have c1 := (H.loc z.1 hV hs hc).2 hu.2.1
  refine ⟨H.unV hs hu z.1 hV hc, fun a => ?_⟩
  obtain ⟨d, b, hb, o⟩ := H.star (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.unc hu c1) a.2
  have o' : a.1 - algebraMap _ _ d.1 = (s - algebraMap _ _ c) * b := sub_eq_iff_eq_add'.2 o
  have h := valuation_mul_lt_one_of_lt_one_of_mem hc (hV b hb)
  refine ⟨d, H.hsum _ hu φ r z.1 hV hc a (o' ▸ h), o' ▸ h, ?_⟩
  rw [o', mul_div_cancel_left₀ _ fun o => by simpa [o] using H.un1 (H.unc hu c1)]
  exact hb
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
