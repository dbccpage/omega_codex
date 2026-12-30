import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Polynomial Filter
open AbsoluteGrothendieck.L0 (Qb)

theorem fixedField_le_adjoin_pair_of_transcendental {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : ProPGrothendieck.BranchedGaloisCover k Q)
    {x : T.KK} (hx : x ∈ fx k T.af ⊤) (ht : Transcendental k x) (N : OpenSubgroup Q) :
    (∀ u ∈ fx k T.af N, IsAlgebraic k⟮x⟯ u) ∧ ∃ z ∈ fx k T.af N, fx k T.af N ≤ k⟮x, z⟯ := by
  let A := fx k T.af ⊤
  let x0 : A := ⟨x, hx⟩
  have ht0 : Transcendental k x0 := fun ha => ht (ha.algHom A.val)
  have hf : FiniteDimensional k⟮x0⟯ A := by
    obtain ⟨_, _, _, _, -⟩ := T.curveCondition
    exact (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k A _ ht0).1
  have hR : relfinrank k⟮x⟯ A = Module.finrank k⟮x0⟯ A := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ A.val, adjoin_map, Set.image_singleton,
      ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  have a : k⟮x⟯ ≤ fx k T.af ⊤ := adjoin_simple_le_iff.2 hx
  have b := a.trans (tower_fixedField_top_le T N)
  have : FiniteDimensional k⟮x⟯ (extendScalars b) := by
    refine Module.finite_of_finrank_pos ?_
    have := (tower_finrank_level_eq_index T _ N.isOpen).1
    rw [← relfinrank_eq_finrank_of_le b, ← relfinrank_mul_relfinrank a (tower_fixedField_top_le T N), relfinrank_eq_finrank_of_le (tower_fixedField_top_le T N)]
    exact Nat.mul_pos (hR ▸ Module.finrank_pos) Module.finrank_pos
  refine ⟨fun u m => (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) (⟨u, m⟩ : extendScalars b)).algHom (extendScalars b).val, ?_⟩
  obtain ⟨z, hz⟩ := Field.exists_primitive_element k⟮x⟯ (extendScalars b)
  have f : extendScalars b = k⟮x⟯⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, IntermediateField.lift_top]
  refine ⟨z, z.2, fun u m => ?_⟩
  rw [← adjoin_simple_adjoin_simple]
  exact f.le m

theorem both_charts_of_level_good_reduction (s0 : S0) : ProPGrothendieck.CurveTowers.A.P.ForAllCoverLayers fun p _ _ _ v D x _ L => x ≠ 0 ∧ ∀ y, y = x ∨ y = x⁻¹ → dsC v D L y ∧ ∀ W, IsSpecialFibrePoint₂ p v W → y ∈ W → dsW v D L y W := by
  intro p _ Y T v D x _ hv hc hx _ O gd
  have rd := gd.1.1
  have x1 : v x = 1 := by simpa using abv_sub_algebraMap_eq_one hv hc rd 0 (by simp)
  have x0 : x ≠ 0 := fun o => by simp [o] at x1
  refine ⟨x0, fun y hy => ?_⟩
  have sm : IsSmoothWithCoordinate v D (fx _ T.af O) y ∧ y ∈ fx (Qb p) T.af ⊤ := by
    rcases hy with rfl | rfl
    · exact ⟨gd.1, hx⟩
    refine ⟨((s0 p _ v D _ Y.odd hv hc x gd.1).2 _ (inv_mem rd.1)).2.2 ⟨inv_mem rd.1, by simp [x1], fun b hb => not_lt.1 fun o => ?_⟩, inv_mem hx⟩
    have e : v (x * b ^ p - 1) < 1 := by rwa [← mul_inv_cancel₀ x0, ← mul_sub, map_mul, x1, one_mul, v.map_sub]
    have e1 := abv_eq_one_of_abv_sub_one_lt_one hv e
    rw [map_mul, x1, one_mul] at e1
    have b0 : b ^ p ≠ 0 := fun o => by simp [o] at e1
    refine (rd.2.2 _ (inv_mem hb)).not_gt ?_
    rwa [inv_pow, ← one_div, sub_div' b0, map_div₀, e1, div_one]
  have tr := transcendental_chart_coordinate hv hc sm.1.1
  have C : dsC v D (fx _ T.af O) y := ⟨hv, hc, sm.1, gd.2.1 y hy, fun h => by
    obtain ⟨h1, z, hz, h2⟩ := fixedField_le_adjoin_pair_of_transcendental T sm.2 tr O
    have := adjoin.finiteDimensional (h1 z hz).isIntegral
    rw [← adjoin_simple_adjoin_simple] at h2
    have h3 : extendScalars h ≤ (Qb p)⟮y⟯⟮z⟯ := h2
    exact FiniteDimensional.of_injective (inclusion h3).toLinearMap (inclusion_injective h3), by
    have le := adjoin_simple_le_iff.2 sm.2
    have : Algebra.IsAlgebraic (extendScalars le) T.KK := (tower_isGalois_fixedField_top T).to_normal.toIsAlgebraic
    have : Algebra.IsAlgebraic _ (extendScalars le) := ⟨fun u => isAlgebraic_iff.2 ((fixedField_le_adjoin_pair_of_transcendental T sm.2 tr ⊤).1 u u.2)⟩
    exact Algebra.IsAlgebraic.trans _ (extendScalars le) _⟩
  exact ⟨C, fun W pt h => ⟨C, pt, h, fun a ha hw => (gd.2.2 W pt a ha hw).imp fun b o => ⟨(chartLocalRing_eq_Lr x0 rd.1 h hy).ge o.1, o.2⟩⟩⟩

theorem ds_of : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs := by
  intro p _ Y T v D x hT hv hc hx dx O gd
  obtain ⟨x0, ch⟩ := ProPGrothendieck.CurveTowers.A.P.both_charts_of_level_good_reduction s0_holds p Y T v D x hT hv hc hx dx O gd
  have xL := gd.1.1.1
  generalize fx (Qb p) T.af O = L at *
  have sz : ∀ y W V, y = x ∨ y = x⁻¹ → dsW v D L y W → IsPlaceTrivialOnConstants (Qb p) V → (∀ a ∈ chartLocalRing L y W, a ∈ V) → PlaceLiesInResidueDisc L x W V := fun y W V e H pl hV => ⟨pl, fun a ha => by
    rw [← chartLocalRing_eq_Lr x0 xL H.hy e] at ha
    exact (H.sz pl hV ha).imp fun c o => ⟨o, (H.loc pl hV ha o).2⟩⟩
  refine ⟨fun V pl => ?_, fun W pt => ?_⟩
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
  obtain ⟨s, hs, hu⟩ := H.par
  obtain ⟨φ, r⟩ := H.ser ⟨s, hs⟩ hu
  refine ⟨(chartLocalRing L y W).toSubring, ⟨s, hs⟩, φ, chartLocalRing_eq_Lr x0 xL hy e, hu, by simpa using r 0 1, fun a => ⟨fun c o => ?_, H.isGreatest_norm_coeff_chartLocalRing _ hu φ r a, H.finiteDimensional_adjoin_coeff _ hu φ r a, ⟨_, (H.dv hs hu).2 a a.2⟩, ?_, ?_⟩,
    fun c c1 => ?_, fun V c z hc => ?_⟩
  · have := r ⟨c, mem_unitBallValuationSubring_iff.2 (hc c ▸ o ▸ H.v1 a.2)⟩ 0
    rw [mul_zero, add_zero, map_zero, mul_zero, add_zero] at this
    exact (congrArg φ (Subtype.ext o)).trans this
  · exact (mul_comm _ _).trans (mul_inv_cancel_left₀ (H.dv hs hu).1 _)
  · ext n
    exact (H.der _ hu φ r n a).trans (PowerSeries.coeff_derivative _ _).symm
  · obtain ⟨V, pl, hV, h⟩ := H.exists_place_containing_chartLocalRing (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.un1 (H.unc hu c1)) (H.unc hu c1).2.1
    exact ⟨V, sz y W V e H pl hV, h⟩
  have hV : ∀ a ∈ chartLocalRing L y W, a ∈ V := fun a ha => let ⟨_, h, _⟩ := z.2 a ((chartLocalRing_eq_Lr x0 xL hy e).le ha); mem_of_valuation_sub_algebraMap_lt_one z.1 h
  have c1 := (H.loc z.1 hV hs hc).2 hu.2.1
  refine ⟨H.unV hs hu z.1 hV hc, fun a => ?_⟩
  obtain ⟨d, b, hb, o⟩ := H.star (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.unc hu c1) a.2
  have o' : a.1 - algebraMap _ _ d.1 = (s - algebraMap _ _ c) * b := sub_eq_iff_eq_add'.2 o
  have h := valuation_mul_lt_one_of_lt_one_of_mem hc (hV b hb)
  refine ⟨d, H.hsum _ hu φ r z.1 hV hc a (o' ▸ h), o' ▸ h, ?_⟩
  rw [o', mul_div_cancel_left₀ _ fun o => by simpa [o] using H.un1 (H.unc hu c1)]
  exact hb
end ProPGrothendieck.CurveTowers.A.P
