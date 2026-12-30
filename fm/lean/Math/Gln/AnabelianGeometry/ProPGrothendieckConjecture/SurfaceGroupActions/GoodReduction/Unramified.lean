import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion

theorem dvd_of_valuation_pow_eq_uniformizer_zpow {k L : Type} [Field k] [Field L] [Algebra k L] {O : Place k L} {t r : L} (ht : IsUnif O t) {q : ℕ} {n : ℤ}
    (h : O.1.valuation r ^ q = O.1.valuation t ^ n) : (q : ℤ) ∣ n := by
  have h0 : 0 < O.1.valuation t := zero_lt_iff.2 (by simpa using ht.1)
  have h1 := ht.2.1
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [pow_zero, ← zpow_zero (O.1.valuation t)] at h
    rw [← (zpow_right_strictAnti₀ h0 h1).injective h]
    simp
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  refine Int.dvd_of_emod_eq_zero (by_contra fun hb => ?_)
  have hb0 : 0 < n % q := lt_of_le_of_ne (Int.emod_nonneg _ hq'.ne') (Ne.symm hb)
  have h2 : O.1.valuation (r / t ^ (n / q)) ^ q = O.1.valuation t ^ (n % q) := by
    rw [map_div₀, map_zpow₀, div_pow, h, ← zpow_natCast, ← zpow_mul, ← zpow_sub₀ h0.ne', Int.emod_def, mul_comm]
  have h3 : O.1.valuation (r / t ^ (n / q)) < 1 := by
    refine lt_of_pow_lt_pow_left₀ q zero_le_one ?_
    rw [h2, one_pow]
    exact zpow_lt_one₀ h0 h1 hb0
  have h4 := pow_le_pow_left₀ (zero_le (a := O.1.valuation (r / t ^ (n / q)))) (ht.2.2 _ h3) q
  rw [h2, ← zpow_natCast] at h4
  exact h4.not_gt (zpow_right_strictAnti₀ h0 h1 (Int.emod_lt_of_pos _ hq'))

theorem towerLevelUnramified_of : G0 → SurfaceActionWeightCriterion.TowerLevelFields → TowerLevelUnramified := by
  intro _ _ p _ Y k _ _ _ T hT N M i hi P
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  have hm : ∀ z, z ∈ fx k T.af N.toSubgroup ↔ ∃ m, i m = z := fun z => by rw [← hi]; rfl
  have hlin : ProfiniteSurfaceGroupLocal.Lin k (T.af.comp N.toSubgroup.subtype) :=
    ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  have hfix : ProfiniteSurfaceGroupLocal.Fix (T.af.comp N.toSubgroup.subtype) i := fun z => by
    rw [← hm, tower_mem_fixedField_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  obtain ⟨h1, -, h3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ N.toSubgroup T.KK _ _ hlin hfix
  obtain ⟨O, hO⟩ := h1 P
  refine ⟨fun q r f hr => ?_, fun d θ hθ hP => ?_⟩
  · by_cases hf : f = 0
    · rw [hf, FunctionFieldAdelesRiemannRoch.ord_zero]
      exact dvd_zero _
    obtain ⟨V, hV⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 O
    obtain ⟨t, ht⟩ : ∃ t, IsUnif V t := by
      obtain ⟨_, _, _, -⟩ := hT.1
      exact exists_isUnif_thm V
    have hu := isUniformizer_tower_of_isUniformizer_base T hT O V t hV ht
    obtain ⟨s, hs⟩ := (hm t.1).1 (tower_fixedField_top_le T _ t.2)
    rw [← hs] at hu
    have hs' : IsUnif P s := ⟨fun e => hu.1 (by rw [e, map_zero]), (valuation_map_lt_one_iff_of_comap_eq₂ _ hO s).1 hu.2.1,
      fun a ha => (valuation_map_le_iff_of_comap_eq _ hO a s).1 (hu.2.2 _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ hO a).2 ha))⟩
    have h4 := FunctionFieldAdelesRiemannRoch.ord_spec P hs' hf
    rw [← map_zpow₀] at h4
    refine dvd_of_valuation_pow_eq_uniformizer_zpow hu (r := r) ?_
    rw [← map_pow, hr, ← map_zpow₀, ← map_zpow₀]
    exact le_antisymm ((valuation_map_le_iff_of_comap_eq _ hO _ _).2 h4.le) ((valuation_map_le_iff_of_comap_eq _ hO _ _).2 h4.ge)
  · have hd := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.movesPlace_translatePlace T.lin.1 d O
    obtain ⟨n, hn⟩ := (h3 (ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.translatePlace T.lin.1 d O) O).1 (by
      rw [hO]
      ext f
      obtain ⟨f, rfl⟩ := θ.surjective f
      rw [hP f, ← hO]
      change i (θ f) ∈ (ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.translatePlace T.lin.1 d O).1 ↔ i f ∈ O.1
      rw [hθ]
      exact (hd _).symm)
    have hn' : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (n : Y.Q) (ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.translatePlace T.lin.1 d O) O := hn
    rw [eq_inv_of_mul_eq_one_right (hT.2 O _ (ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.movesPlace_mul hd hn'))]
    exact N.toSubgroup.inv_mem n.2

end ProPGrothendieck.CurveFamilyReduction
