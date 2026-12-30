import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} {n : ℕ} {V : X.ValuationRings} {b : Place (Qb p) L}
theorem place_valuation_le_iff_of_comap_eq (hb : V.comap (algebraMap L _) = b.1) (x y : L) : b.1.valuation x ≤ b.1.valuation y ↔ V.valuation (x : X.Ω) ≤ V.valuation (y : X.Ω) := by
  have : b.1.valuation.IsEquiv (V.valuation.comap (algebraMap L X.Ω)) := Valuation.isEquiv_iff_val_le_one.2 fun {z} => by
    rw [ValuationSubring.valuation_le_one_iff, ← hb, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; rfl
  exact this x y
theorem place_valuation_lt_one_iff_of_comap_eq (hb : V.comap (algebraMap L _) = b.1) (x : L) : b.1.valuation x < 1 ↔ V.valuation (x : X.Ω) < 1 := by
  simpa using (place_valuation_le_iff_of_comap_eq hb 1 x).not
theorem exists_isUnif_of_gn (hL : IsFunctionFieldOfGenus (Qb p) L n) (b : Place (Qb p) L) : ∃ u, IsUnif b u := by
  obtain ⟨_, _, _, -⟩ := hL
  exact exists_isUnif_thm b
theorem un_iff_isUnif (hL : IsFunctionFieldOfGenus (Qb p) L n) (hb : V.comap (algebraMap L _) = b.1) (u : L) : IsUniformiserIn X L V u ↔ IsUnif b u := by
  constructor
  · rintro ⟨-, a, c⟩
    have k : ∀ w : L, b.1.valuation w < 1 → b.1.valuation w ≤ b.1.valuation u := fun w h => (place_valuation_le_iff_of_comap_eq hb _ _).2 (c w w.2 ((place_valuation_lt_one_iff_of_comap_eq hb _).1 h))
    refine ⟨fun e => ?_, (place_valuation_lt_one_iff_of_comap_eq hb _).2 a, k⟩
    obtain ⟨w, h⟩ := exists_isUnif_of_gn hL b
    exact h.1 (by simpa [e] using k w h.2.1)
  · rintro ⟨-, a, c⟩
    exact ⟨u.2, (place_valuation_lt_one_iff_of_comap_eq hb _).1 a, fun w m h => (place_valuation_le_iff_of_comap_eq hb ⟨w, m⟩ u).1 (c _ ((place_valuation_lt_one_iff_of_comap_eq hb ⟨w, m⟩).2 h))⟩
theorem cg_iff_nuO (hL : IsFunctionFieldOfGenus (Qb p) L n) (hb : V.comap (algebraMap L _) = b.1) (γ : X.Ω ≃ₐ[L] X.Ω) (s : X.Au) (e : ∀ z, s z = γ z) : IsCanonicalInertiaGenerator X L V s ↔ CurveSurfaceGroup.NuO p X.ζ b V γ := by
  constructor
  · rintro ⟨-, a, c⟩
    exact ⟨⟨hb, fun z => e z ▸ (smul_valuationSubring_eq_iff₂.1 a z).symm⟩, fun t m r h k => e r ▸ c t m r ((un_iff_isUnif hL hb t).2 h) k⟩
  · rintro ⟨⟨-, a⟩, c⟩
    exact ⟨mem_Fx_iff_forall_apply_eq.2 fun z m => (e z).trans (γ.commutes ⟨z, m⟩), smul_valuationSubring_eq_iff₂.2 fun z => e z ▸ (a z).symm,
      fun t m r h k => (e r).trans (c ⟨t, h.1⟩ m r ((un_iff_isUnif hL hb ⟨t, h.1⟩).1 h) k)⟩
theorem exists_valuation_eq_uniformizer_pow₄ (hL : IsFunctionFieldOfGenus (Qb p) L n) (hb : V.comap (algebraMap L _) = b.1) (f : X.Ω) (m : f ∈ L) (h0 : f ≠ 0) (hf : f ∈ V) :
    ∃ e : ℕ, ∀ u, IsUniformiserIn X L V u → V.valuation f = V.valuation u ^ e := by
  have hL' := hL
  obtain ⟨_, _, _, -⟩ := hL'
  have a : (⟨f, m⟩ : L) ∈ b.1 := hb ▸ hf
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le ((FunctionFieldAdelesRiemannRoch.mem_iff_ord b _).1 a)
  refine ⟨e, fun u h => ?_⟩
  have k := FunctionFieldAdelesRiemannRoch.ord_spec b ((un_iff_isUnif hL hb ⟨u, h.1⟩).1 h) (f := ⟨f, m⟩) fun z => h0 (congrArg Subtype.val z)
  rw [he, zpow_natCast, ← map_pow] at k
  rw [← map_pow]
  exact le_antisymm ((place_valuation_le_iff_of_comap_eq hb _ _).1 k.le) ((place_valuation_le_iff_of_comap_eq hb _ _).1 k.ge)
theorem eq_zero_of_forall_valuation_le_pow (v : IsPlaceTrivialOnConstants ℚ_[p] V) {u d : X.Ω} (h0 : u ≠ 0) (h1 : V.valuation u < 1) (h : ∀ n : ℕ, V.valuation d ≤ V.valuation u ^ n) : d = 0 := by
  classical
  by_contra hd
  have ht : Transcendental (Qb p) u := fun a => by
    obtain ⟨c, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
    exact h0 (by rw [(valuation_c_lt_one_iff v).1 h1, map_zero])
  have := isAlgebraic_adjoin_transcendental ht
  have mu : u ∈ adjoin (Qb p) (({u, d} : Finset X.Ω) : Set X.Ω) := subset_adjoin _ _ (by simp)
  obtain ⟨n, g⟩ := exists_genus_of_adjoin_finset u ht {u, d} _ rfl mu
  have := isAlgebraic_of_gn g
  obtain ⟨b, hb⟩ := (@pl_iff_exists_place_comap_eq₂ _ _ _ _ this V).1 v
  obtain ⟨w, hw⟩ := exists_isUnif_of_gn g b
  have k := (un_iff_isUnif g hb w).2 hw
  obtain ⟨e, he⟩ := exists_valuation_eq_uniformizer_pow₄ g hb d (subset_adjoin _ _ (by simp)) hd ((V.valuation_le_one_iff _).1 (by simpa using h 0))
  have w0 : 0 < V.valuation (w : X.Ω) := (Valuation.pos_iff _).2 fun z => hw.1 (Subtype.ext z)
  have := (he _ k).ge.trans ((h (e + 1)).trans (pow_le_pow_left₀ zero_le (k.2.2 u mu h1) _))
  exact absurd this (not_le.2 (pow_lt_pow_right_of_lt_one₀ w0 k.2.1 e.lt_succ_self))
theorem mem_fixing_of_uniformizer_of_smul_eq (v : IsPlaceTrivialOnConstants ℚ_[p] V) {u : X.Ω} (h0 : u ≠ 0) (h : IsUniformiserIn X L V u) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert u X.ConstantField₃)) (e : s • V = V) : s ∈ X.PointwiseFixingSubgroup L := by
  obtain ⟨su, sc⟩ := mem_Fx_insert_Cs_iff.1 hs
  have k : ∀ n : ℕ, ∀ f ∈ L, f ∈ V → V.valuation (s f - f) ≤ V.valuation u ^ n := fun n => by
    induction n with
    | zero => exact fun f _ m => by simpa using (V.valuation_le_one_iff _).2 (sub_mem ((smul_valuationSubring_eq_iff₂.1 e f).2 m) m)
    | succ n ih =>
      intro f l m
      have a : f - X.c (X.ev V f) ∈ L := sub_mem l (L.algebraMap_mem _)
      obtain ⟨g, hg⟩ := (V.valuation_le_iff _ _).1 (h.2.2 _ a (valuation_sub_placeValue_lt_one v m))
      have gl : (g : X.Ω) ∈ L := by rw [eq_div_of_mul_eq h0 hg]; exact div_mem a h.1
      have : s f - f = (s g - g) * u := by
        have := congrArg s hg
        rw [map_mul, map_sub, su, sc] at this
        linear_combination hg - this
      rw [this, map_mul, pow_succ]
      exact mul_le_mul_left (ih g gl g.2) _
  refine mem_Fx_iff_forall_apply_eq.2 fun f l => ?_
  rcases V.mem_or_inv_mem f with m | m
  · exact sub_eq_zero.1 (eq_zero_of_forall_valuation_le_pow v h0 h.2.1 fun n => k n f l m)
  · simpa using sub_eq_zero.1 (eq_zero_of_forall_valuation_le_pow v h0 h.2.1 fun n => k n _ (inv_mem l) m)
theorem curveGroupComparison_holds : CurveGroupComparison := fun _ _ X _ L _ hL =>
  have := isAlgebraic_of_gn hL
  ⟨this, algEquivMulEquivFixing X L, fun _ _ => rfl, isOpen_preimage_algEquivMulEquivFixing_iff, fun V => ⟨pl_iff_exists_place_comap_eq₂ V, fun b hb => ⟨exists_isUnif_of_gn hL b, un_iff_isUnif hL hb, fun γ => cg_iff_nuO hL hb γ _ fun _ => rfl,
    fun V' => hb ▸ comap_eq_comap_iff_exists_smul_eq V V', exists_valuation_eq_uniformizer_pow₄ hL hb, fun u h _ => mem_fixing_of_uniformizer_of_smul_eq ((pl_iff_exists_place_comap_eq₂ V).2 ⟨b, hb⟩) (fun z => ((un_iff_isUnif hL hb ⟨u, h.1⟩).1 h).1 (Subtype.ext z)) h⟩⟩⟩
theorem curveGroupComparison_of_ev : PlaceValuesAndConjugacy → CurveGroupComparison := fun _ => curveGroupComparison_holds
end ProPGrothendieck.SurfaceActionWeightCriterion
