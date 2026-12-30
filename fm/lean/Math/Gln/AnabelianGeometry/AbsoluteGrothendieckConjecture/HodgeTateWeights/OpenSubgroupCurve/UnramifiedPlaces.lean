import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.PlacesOverPoint

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem valuation_le_valuation_un_of_inertia_fixed {O : ValuationSubring (RatFuncAlgClosure p)} {d : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O d) {z : RatFuncAlgClosure p} (hz0 : z ≠ 0)
    (hz : O.valuation z < 1) (hf : ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → δ z = z) : O.valuation z ≤ O.valuation (un p d) := by
  obtain ⟨W, h1, h2⟩ := In.exists_place_comap_eq_and_isUnif p hO
  have hk := In.algebraMap_const_mem_of_over p hO
  obtain ⟨s, e, hsE, hs0, he, -, hval, hall, hres, -, -, hex⟩ := stabiliser_action_finite_level (k := Qb p) h1 h2
    (FiniteGaloisIntermediateField.adjoin (RatFunc (Qb p)) {z}).toIntermediateField
  have hzE := FiniteGaloisIntermediateField.subset_adjoin (RatFunc (Qb p)) {z} (rfl : z ∈ ({z} : Set (RatFuncAlgClosure p)))
  rw [← un_eq_algebraMap_ratFunc] at hval
  have hv0 : 0 < O.valuation s := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hs0)
  have hs1 : O.valuation s < 1 := by
    by_contra hn
    exact absurd (hval ▸ hO.2) (not_lt.2 (one_le_pow₀ (not_lt.1 hn)))
  obtain ⟨m, hm⟩ := hall z hzE hz0
  have hm0 : 0 < m := by
    rw [hm] at hz
    exact (zpow_lt_one_iff_right_of_lt_one₀ hv0 hs1).1 hz
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  rw [zpow_natCast] at hm
  have hsm : s ^ m ≠ 0 := pow_ne_zero _ hs0
  obtain ⟨c0, hc0, hu⟩ := hres (z / s ^ m) (div_mem hzE (pow_mem hsE m))
    (by rw [map_div₀, map_pow, hm, div_self (pow_ne_zero _ hv0.ne')])
  have : NeZero (e : Qb p) := ⟨Nat.cast_ne_zero.2 he.ne'⟩
  obtain ⟨c, hc⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) e
  obtain ⟨σ, hσ, hact⟩ := hex c hc.pow_eq_one
  have h3 := actsByConstant_mul hk (acts_unit hk hσ hc0 hu) (actsByConstant_pow hk hact m)
  rw [div_mul_cancel₀ _ hsm, one_mul] at h3
  unfold actsByConstant at h3
  rw [hf σ hσ, div_self hz0, ← map_one (algebraMap (Qb p) (RatFuncAlgClosure p))] at h3
  have h4 : e ∣ m := hc.dvd_of_pow_eq_one m (eq_of_congruentToConstant_algebraMap hk h3).symm
  rw [hm, hval]
  exact pow_le_pow_right_of_le_one' hs1.le (Nat.le_of_dvd (by omega) h4)

theorem par_x_sub_algebraMap_of_stabiliser_le {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A) (j : T.KK →ₐ[RatFunc (Qb p)] RatFuncAlgClosure p) (hE : T.E = ⊤)
    {π : RatFuncAbsGaloisGroup p →* X.F} (hj : ∀ (γ : RatFuncAbsGaloisGroup p) (z : T.KK), j (T.a (π γ) z) = γ (j z)) (V : Subgroup X.F)
    (O : Place (Qb p) T.KK) {a : Qb p} (hO : O.1.valuation (T.x - algebraMap (Qb p) T.KK a) < 1)
    (hV : ∀ f : X.F, T.MapsPlaceTo₄ f O O → f ∈ V) : T.Par V O (T.x - algebraMap (Qb p) T.KK a) := by
  have h0 : T.x - algebraMap (Qb p) T.KK a ≠ 0 := fun h0 =>
    un_ne_zero₂ p (some a) (by rw [← embedding_x_sub_eq_un T j, h0, map_zero])
  refine ⟨?_, h0, hO, fun z hz hv => ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
    exact sub_mem ((T.M V).algebraMap_mem _) ((T.M V).algebraMap_mem _)
  by_cases hz0 : z = 0
  · rw [hz0, map_zero]
    exact zero_le
  obtain ⟨Ot, h1, h2⟩ := exists_valuationSubring_comap_eq_ov_some T j O hO
  rw [← h1] at hv ⊢
  rw [comap_valuation_lt_one_iff₆] at hv
  rw [comap_valuation_le_iff₆ _ _ h0]
  show Ot.valuation (j z) ≤ Ot.valuation (j _)
  rw [embedding_x_sub_eq_un]
  refine valuation_le_valuation_un_of_inertia_fixed h2 ((map_ne_zero_iff _ j.toRingHom.injective).2 hz0) hv fun δ hδ => ?_
  have h3 := place_mv_of_comap_eq T j hE hj h1 h1 hδ
  rw [← hj, hz (π δ) ⟨h3.1, hV _ h3⟩]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
