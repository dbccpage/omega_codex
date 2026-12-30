import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.DerivativeOne

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {S : NodalCurveWithGroup p Y.Q Y.g} {T : BranchedGaloisCover (Qb p) Y.Q}
structure isSmoothFibreTower (i : T.KK →ₐ[Qb p] S.X.Ω) (t : T.KK) (D : Derivation (Qb p) S.X.Ω S.X.Ω) (D' : Derivation (Qb p) T.KK T.KK) : Prop where
  k0 : S.k = 0
  r0 : S.r = 0
  auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g
  img : (fx (Qb p) T.af ⊤).map i = S.M 0
  sur : ∀ q, ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), S.π 0 s = q
  eqv : ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), ∀ z, i (T.af (S.π 0 s) z) = s (i z)
  fix : ∀ z, (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), S.π 0 s = 1 → s z = z) → z ∈ i.range
  mt : t ∈ fx (Qb p) T.af ⊤
  it : i t = S.t
  d : D S.t = 1
  d' : D' t = 1
variable (i : T.KK →ₐ[Qb p] S.X.Ω)
def twistedEmbedding (f : Y.Q) : T.KK →ₐ[Qb p] S.X.Ω := i.comp { (T.af f⁻¹ : T.KK →+* T.KK) with commutes' := T.lin.1 _ }
theorem twistedEmbedding_apply (f : Y.Q) (z : T.KK) : twistedEmbedding i f z = i (T.af f⁻¹ z) := rfl
theorem twistedEmbedding_mem_fieldRange (f : Y.Q) (z : T.KK) : twistedEmbedding i f z ∈ i.fieldRange := ⟨_, rfl⟩
theorem exists_twistedEmbedding_eq (f : Y.Q) {x : S.X.Ω} (h : x ∈ i.fieldRange) : ∃ z, twistedEmbedding i f z = x := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨T.af f z, by rw [twistedEmbedding_apply, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
def twistedEmbeddingPi : T.KK →ₗ[Qb p] (Y.Q → Fin (S.r + 1) → S.X.Ω) := LinearMap.pi fun f => LinearMap.pi fun _ => (twistedEmbedding i f).toLinearMap
theorem twistedEmbeddingPi_apply (z : T.KK) (f : Y.Q) (v : Fin (S.r + 1)) : twistedEmbeddingPi i z f v = twistedEmbedding i f z := rfl
theorem twistedEmbeddingPi_injective : Function.Injective (twistedEmbeddingPi i) := fun _ _ h => (twistedEmbedding i 1).injective (congrFun (congrFun h 1) 0)
variable {i} {t : T.KK} {D : Derivation (Qb p) S.X.Ω S.X.Ω} {D' : Derivation (Qb p) T.KK T.KK} (H : isSmoothFibreTower i t D D') {W : S.X.ValuationRings} {u : S.X.Ω}
include H
theorem fin_vertex_eq_zero (v : Fin (S.r + 1)) : v = 0 := Fin.ext (by have := v.2; have := H.r0; simp; omega)
theorem not_mk_place (v : Fin (S.r + 1)) : ¬ S.IsMarkedPlaceAtVertex v W := fun ⟨b, _⟩ => by have := b.1.2; have := H.k0; omega
theorem m_zero_le_fieldRange : S.M 0 ≤ i.fieldRange := H.img ▸ fun _ ⟨z, _, e⟩ => ⟨z, e⟩
theorem twistedEmbedding_t (f : Y.Q) : twistedEmbedding i f t = S.t := by rw [twistedEmbedding_apply, (tower_mem_fixedField_top_iff T t).1 H.mt, H.it]
theorem twistedEmbedding_derivation (f : Y.Q) (z : T.KK) : twistedEmbedding i f (D' z) = D (twistedEmbedding i f z) := by
  simpa [H.d'] using map_derivation_eq_mul_derivation T (twistedEmbedding i f) H.mt D (by rw [twistedEmbedding_t H, H.d]) D' z
theorem t_sub_const_mem_and_derivation_eq_one (a : Qb p) : S.t - S.X.c a ∈ i.fieldRange ∧ D (S.t - S.X.c a) = 1 :=
  ⟨sub_mem (m_zero_le_fieldRange H (S.curveCondition 0).1) (IntermediateField.algebraMap_mem _ a), by rw [map_sub, H.d, c_eq_algebraMap₂, D.map_algebraMap, sub_zero]⟩
omit H in
theorem exists_valuationSubring_over_place (i : T.KK →ₐ[Qb p] S.X.Ω) (f : Y.Q) (P : Place (Qb p) T.KK) : ∃ W : S.X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧ ∀ z, z ∈ P.1 ↔ twistedEmbedding i f z ∈ W := by
  obtain ⟨W, h⟩ := exists_valuationSubring_comap_eq₄ (twistedEmbedding i f).toRingHom P.1
  have e : ∀ z, z ∈ P.1 ↔ twistedEmbedding i f z ∈ W := fun z => h ▸ Iff.rfl
  exact ⟨W, Pl_iff_ne_top_and_c_mem.2 ⟨fun o => P.2.2 (top_unique fun z _ => (e z).2 (o ▸ trivial)), fun a => (twistedEmbedding i f).commutes a ▸ (e _).1 (P.2.1 a)⟩, e⟩
variable (v : IsPlaceTrivialOnConstants ℚ_[p] W)
include v
omit H in
theorem exists_ne_zero_un : ∃ u, u ≠ 0 ∧ IsUniformiserIn S.X (S.M 0) W u := by
  have hL := (S.curveCondition 0).2
  have := isAlgebraic_of_gn hL
  obtain ⟨b, hb⟩ := (pl_iff_exists_place_comap_eq₂ (L := S.M 0) W).1 v
  obtain ⟨u, hu⟩ := exists_isUnif_of_gn hL b
  exact ⟨u, by simpa using hu.1, (un_iff_isUnif hL hb u).2 hu⟩
theorem exists_place_under_valuationSubring (f : Y.Q) : ∃ P : Place (Qb p) T.KK, ∀ z, z ∈ P.1 ↔ twistedEmbedding i f z ∈ W := by
  refine ⟨⟨W.comap (twistedEmbedding i f).toRingHom, fun c => ?_, fun e => ?_⟩, fun _ => Iff.rfl⟩
  · show twistedEmbedding i f _ ∈ W
    rw [AlgHom.commutes]
    exact c_mem_valuationSubring v c
  · obtain ⟨u, u0, hu⟩ := exists_ne_zero_un v
    obtain ⟨z, hz⟩ := exists_twistedEmbedding_eq i f (inv_mem (m_zero_le_fieldRange H hu.1))
    have : z ∈ W.comap (twistedEmbedding i f).toRingHom := e ▸ trivial
    exact ((valuation_lt_one_iff_eq_zero_or_inv_notMem₃ W u).1 hu.2.1).resolve_left u0 (hz ▸ this)
theorem fixes_fieldRange_of_smul_eq {s : S.X.Au} (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M 0)) (e : s • W = W) : ∀ x ∈ i.fieldRange, s x = x := by
  obtain ⟨P, hP⟩ := exists_place_under_valuationSubring H v 1
  simp only [twistedEmbedding_apply, inv_one, map_one, RingAut.one_apply] at hP
  have := H.auxiliaryFullCondition.2 P (S.π 0 s) fun z => by rw [hP, hP, H.eqv s hs, smul_valuationSubring_eq_iff₂.1 e]
  rintro _ ⟨z, rfl⟩
  have h := H.eqv s hs z
  rw [this, map_one] at h
  exact h.symm
theorem isUniformizerOn_and_derivation_ne_zero (hu : IsUniformiserIn S.X (S.M 0) W u) : isUniformizerOn i.fieldRange W u ∧ D u ≠ 0 := by
  have u0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨w, w0, hw⟩ := exists_ne_zero_un v
    exact w0 (by simpa using hu.2.2 w hw.1 hw.2.1)
  have h := isUniformizerOn_of_stabilizer_fixes v Y.odd (m_zero_le_fieldRange H hu.1) u0 hu.2.1 fun s hs e => fixes_fieldRange_of_smul_eq H v (mem_fixing_of_uniformizer_of_smul_eq v u0 hu hs e) e
  obtain ⟨a, ha⟩ := exists_valuation_sub_const_ne_one v S.t
  exact ⟨h, (valuation_le_derivation_iff_mul_lt_one v h D (t_sub_const_mem_and_derivation_eq_one H a).1 (t_sub_const_mem_and_derivation_eq_one H a).2 ha).1⟩
theorem valuation_derivation_le_of_un (hu : IsUniformiserIn S.X (S.M 0) W u) {x : S.X.Ω} (m : x ∈ i.fieldRange) (o : x ∈ W) : W.valuation (D x) ≤ W.valuation (D u) :=
  have : CharZero S.X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  valuation_derivation_le_uniformizer (isRationalPlace_of_place v) D (isUniformizerOn_and_derivation_ne_zero H v hu).1 m o
theorem exists_eq_mul_derivation_iff_valuation_le (hu : IsUniformiserIn S.X (S.M 0) W u) {f : Y.Q} {P : Place (Qb p) T.KK} (hP : ∀ z, z ∈ P.1 ↔ twistedEmbedding i f z ∈ W) (z : T.KK) :
    (∃ a ∈ P.1, ∃ b ∈ P.1, z = b * D' a) ↔ W.valuation (twistedEmbedding i f z) ≤ W.valuation (D u) := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [map_mul, map_mul, twistedEmbedding_derivation H]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 ((hP b).1 hb))).trans (valuation_derivation_le_of_un H v hu (twistedEmbedding_mem_fieldRange i f a) ((hP a).1 ha))
  · intro h
    have d0 := (isUniformizerOn_and_derivation_ne_zero H v hu).2
    obtain ⟨a, rfl⟩ := exists_twistedEmbedding_eq i f (m_zero_le_fieldRange H hu.1)
    refine ⟨a, (hP a).2 ((W.valuation_le_one_iff _).1 hu.2.1.le), z / D' a, (hP _).2 ((W.valuation_le_one_iff _).1 ?_), (div_mul_cancel₀ _ fun e => d0 ?_).symm⟩
    · rw [map_div₀, map_div₀, twistedEmbedding_derivation H]
      exact div_le_one_of_le₀ h zero_le
    · rw [← twistedEmbedding_derivation H, e, map_zero]
theorem zr_iff_valuation_lt_derivation (hu : IsUniformiserIn S.X (S.M 0) W u) (x : S.X.Ω) : DualisingSectionVanishesAt S x 0 W ↔ W.valuation x < W.valuation (D u) := by
  simp only [DualisingSectionVanishesAt, if_neg (not_mk_place H 0), one_mul]
  refine ⟨fun ⟨_, u1, D1, h1, h2, h3⟩ => h3.trans_le ?_, fun h => ⟨v, u, D, H.d, hu, h⟩⟩
  have H1 : isSmoothFibreTower i t D1 D' := { H with d := h1 }
  obtain ⟨a, rfl⟩ := exists_twistedEmbedding_eq i 1 (m_zero_le_fieldRange H h2.1)
  rw [← twistedEmbedding_derivation H1, twistedEmbedding_derivation H]
  exact valuation_derivation_le_of_un H v hu (twistedEmbedding_mem_fieldRange i 1 a) ((W.valuation_le_one_iff _).1 h2.2.1.le)
omit v in
theorem local_conditions_iff_valuation_le_derivation {x : S.X.Ω} (m : x ∈ i.fieldRange) : ((∀ V ∈ S.X.PP S.t S.Bᶜ, x ∈ V) ∧
    (∀ V ∈ S.X.PP S.t S.B, ∀ w, w = (S.t - S.X.c (S.X.ev V S.t)) * x → w ∈ V ∧ (S.IsMarkedPlaceAtVertex 0 V ∨ V.valuation w < 1)) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → S.t ∉ V → V.valuation (S.t * x) < 1) ↔
    ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ u, IsUniformiserIn S.X (S.M 0) V u → V.valuation x ≤ V.valuation (D u) := by
  have A : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ u, IsUniformiserIn S.X (S.M 0) V u → S.t ∈ V → (V.valuation x ≤ V.valuation (D u) ↔ V.valuation ((S.t - S.X.c (S.X.ev V S.t)) * x) < 1) :=
    fun V v u hu h => (valuation_le_derivation_iff_mul_lt_one v (isUniformizerOn_and_derivation_ne_zero H v hu).1 D (t_sub_const_mem_and_derivation_eq_one H _).1 (t_sub_const_mem_and_derivation_eq_one H _).2 (valuation_sub_placeValue_lt_one v h).ne).2 x m
  have B : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ u, IsUniformiserIn S.X (S.M 0) V u → S.t ∉ V → (V.valuation x ≤ V.valuation (D u) ↔ V.valuation (S.t * x) < 1) :=
    fun V v u hu h => (valuation_le_derivation_iff_mul_lt_one v (isUniformizerOn_and_derivation_ne_zero H v hu).1 D (m_zero_le_fieldRange H (S.curveCondition 0).1) H.d fun e => h ((V.valuation_le_one_iff _).1 e.le)).2 x m
  constructor
  · rintro ⟨h1, h2, h3⟩ V v u hu
    by_cases h : S.t ∈ V
    · rw [A V v u hu h]
      by_cases b : S.X.ev V S.t ∈ S.B
      · exact (h2 V ⟨v, h, b⟩ _ rfl).2.resolve_left (not_mk_place H 0)
      · rw [map_mul]
        exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (h1 V ⟨v, h, b⟩))).trans_lt (valuation_sub_placeValue_lt_one v h)
    · exact (B V v u hu h).2 (h3 V v h)
  · intro h
    refine ⟨fun V hV => ?_, fun V hV w e => ?_, fun V v n => ?_⟩
    · obtain ⟨u, -, hu⟩ := exists_ne_zero_un hV.1
      have w := t_sub_const_mem_and_derivation_eq_one H (S.X.ev V S.t)
      have l := valuation_sub_placeValue_lt_one hV.1 hV.2.1
      have P := isUniformizerOn_of_stabilizer_fixes hV.1 Y.odd w.1 (fun e => by simpa [e] using w.2) l fun s hs e => fixes_fieldRange_of_smul_eq H hV.1 (S.et 0 V hV s (by
        obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
        rw [map_sub, b, sub_left_inj] at a
        exact mem_Fx_insert_Cs_iff.2 ⟨a, b⟩) e) e
      have := ((valuation_le_derivation_iff_mul_lt_one hV.1 P D w.1 w.2 l.ne).2 x m).2 ((A V hV.1 u hu hV.2.1).1 (h V hV.1 u hu))
      rwa [w.2, map_one, V.valuation_le_one_iff] at this
    · obtain ⟨u, -, hu⟩ := exists_ne_zero_un hV.1
      have := e ▸ (A V hV.1 u hu hV.2.1).1 (h V hV.1 u hu)
      exact ⟨(V.valuation_le_one_iff _).1 this.le, Or.inr this⟩
    · obtain ⟨u, -, hu⟩ := exists_ne_zero_un v
      exact (B V v u hu n).1 (h V v u hu)
end
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {S : NodalCurveWithGroup p Y.Q Y.g} {T : BranchedGaloisCover (Qb p) Y.Q} {i : T.KK →ₐ[Qb p] S.X.Ω}
  {t : T.KK} {D : Derivation (Qb p) S.X.Ω S.X.Ω} {D' : Derivation (Qb p) T.KK T.KK} (H : isSmoothFibreTower i t D D')
include H
theorem exists_twistedEmbeddingPi_eq_of_lf {O : Subgroup Y.Q} {G : Y.Q → Fin (S.r + 1) → S.X.Ω} (h : S.IsLayerDualisingSection O G) : ∃ z, twistedEmbeddingPi i z = G := by
  obtain ⟨z, hz⟩ := H.fix (G 1 0) fun s hs e => by simpa [e] using (h.1 1 0).2.1 s hs
  refine ⟨z, funext fun f => funext fun v => ?_⟩
  obtain rfl := fin_vertex_eq_zero H v
  obtain ⟨s, hs, e⟩ := H.sur f⁻¹
  rw [twistedEmbeddingPi_apply, twistedEmbedding_apply, ← (h.1 f 0).2.1 s hs, e, mul_inv_cancel, ← e, H.eqv s hs, ← hz]
  rfl
theorem lf_twistedEmbeddingPi_iff (O : Subgroup Y.Q) (z : T.KK) : S.IsLayerDualisingSection O (twistedEmbeddingPi i z) ↔ z ∈ fx (Qb p) T.af O ∧ ∀ P : Place (Qb p) T.KK, ∃ a ∈ P.1, ∃ b ∈ P.1, z = b * D' a := by
  constructor
  · intro h
    refine ⟨(tower_mem_fixedField_iff T O z).2 fun o ho => i.injective ?_, fun P => ?_⟩
    · simpa [twistedEmbeddingPi_apply, twistedEmbedding_apply] using (h.1 1 0).1 o⁻¹ (inv_mem ho)
    · obtain ⟨W, v, hP⟩ := exists_valuationSubring_over_place i 1 P
      obtain ⟨u, -, hu⟩ := exists_ne_zero_un v
      exact (exists_eq_mul_derivation_iff_valuation_le H v hu hP z).2 ((local_conditions_iff_valuation_le_derivation H (twistedEmbedding_mem_fieldRange i 1 z)).1 (h.1 1 0).2.2 W v u hu)
  · rintro ⟨h1, h2⟩
    refine ⟨fun f v => ?_, fun _ e => by have := e.2; have := H.k0; omega⟩
    obtain rfl := fin_vertex_eq_zero H v
    refine ⟨fun o ho => ?_, fun s hs => ?_, (local_conditions_iff_valuation_le_derivation H (twistedEmbedding_mem_fieldRange i f z)).2 fun W v u hu => ?_⟩
    · rw [twistedEmbeddingPi_apply, twistedEmbeddingPi_apply, twistedEmbedding_apply, twistedEmbedding_apply, mul_inv_rev, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff T O z).1 h1 _ (inv_mem ho)]
    · rw [twistedEmbeddingPi_apply, twistedEmbeddingPi_apply, twistedEmbedding_apply, twistedEmbedding_apply, ← H.eqv s hs, ← RingAut.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
    · obtain ⟨P, hP⟩ := exists_place_under_valuationSubring H v f
      exact (exists_eq_mul_derivation_iff_valuation_le H v hu hP z).1 (h2 P)
omit H in
theorem valuation_mul_sub_lt_one_iff_twistedEmbedding {f : Y.Q} {W : S.X.ValuationRings} {P : Place (Qb p) T.KK} (hP : ∀ z, z ∈ P.1 ↔ twistedEmbedding i f z ∈ W) (z w : T.KK) (c : Qb p) :
    P.1.valuation (z * w - algebraMap _ _ c) < 1 ↔ W.valuation (twistedEmbedding i f z * twistedEmbedding i f w - S.X.c c) < 1 := by
  rw [c_eq_algebraMap₂, ← (twistedEmbedding i f).commutes, ← map_mul, ← map_sub, valuation_lt_one_iff_eq_zero_or_inv_notMem₃, valuation_lt_one_iff_eq_zero_or_inv_notMem₃, hP, map_inv₀, map_eq_zero]
theorem smoothFibreTower_level_of_cz {G : Type} [Group G] (r : Y.Q →* G) {h : ℕ} {ω ρ F} (c : IsLayerChowData (h := h) S r ω ρ F) : ∃ ω', C.SpansRegularForms T r ω' t ∧ IsLinearSystemWithForm T r ω' ρ F := by
  have hω := fun k => (c.sp (ω k)).2 (Submodule.subset_span ⟨k, rfl⟩)
  choose ω' e using fun k => exists_twistedEmbeddingPi_eq_of_lf H (hω k)
  obtain rfl : ω = twistedEmbeddingPi i ∘ ω' := (funext e).symm
  have ev : ∀ (a : Fin h → Qb p) f v, (∑ k, a k • (twistedEmbeddingPi i ∘ ω') k) f v = ∑ k, a k • twistedEmbedding i f (ω' k) := fun a f v => by
    simp [Finset.sum_apply, twistedEmbeddingPi_apply]
  have rg : ∀ f W, IsPlaceTrivialOnConstants ℚ_[p] W → ∀ u, IsUniformiserIn S.X (S.M 0) W u → ∀ k, W.valuation (twistedEmbedding i f (ω' k)) ≤ W.valuation (D u) := fun f W v u hu k =>
    (local_conditions_iff_valuation_le_derivation H (twistedEmbedding_mem_fieldRange i f _)).1 ((hω k).1 f 0).2.2 W v u hu
  refine ⟨ω', ⟨H.mt, D', H.d', fun z => ?_⟩, c.li.of_comp _, fun q k => i.injective ?_, fun a b => (c.ze a b).trans ⟨?_, ?_⟩⟩
  · rw [← lf_twistedEmbeddingPi_iff H, c.sp, Set.range_comp, Submodule.apply_mem_span_image_iff_mem_span (twistedEmbeddingPi_injective i)]
  · simpa [twistedEmbeddingPi_apply, twistedEmbedding_apply, Finset.sum_apply] using congrFun (c.ac q k 1) 0
  · rintro ⟨f, v, W, h1, h2⟩
    obtain rfl := fin_vertex_eq_zero H v
    have v := h1.1
    obtain ⟨u, -, hu⟩ := exists_ne_zero_un v
    have d0 := (isUniformizerOn_and_derivation_ne_zero H v hu).2
    obtain ⟨P, hP⟩ := exists_place_under_valuationSubring H v f
    obtain ⟨u0, rfl⟩ := exists_twistedEmbedding_eq i f (m_zero_le_fieldRange H hu.1)
    have dp := (Valuation.pos_iff W.valuation).2 d0
    have sp := fun k => valuation_sub_placeValue_lt_one v (f := (D (twistedEmbedding i f u0))⁻¹ * twistedEmbedding i f (ω' k)) ((W.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀, inv_mul_le_one₀ dp]; exact rg f W v _ hu k))
    have key : ∀ a : Fin h → Qb p, DualisingSectionVanishesAt S ((∑ k, a k • (twistedEmbeddingPi i ∘ ω') k) f 0) 0 W ↔ a ⬝ᵥ (fun k => S.X.ev W ((D (twistedEmbedding i f u0))⁻¹ * twistedEmbedding i f (ω' k))) = 0 := fun a => by
      rw [zr_iff_valuation_lt_derivation H v hu, ev, ← valuation_sum_lt_one_iff_dotProduct_eq_zero v _ _ a sp, ← inv_mul_lt_one₀ dp, ← map_inv₀, ← map_mul, Finset.mul_sum]
      simp only [mul_smul_comm]
    refine ⟨P, _, ⟨fun y0 => c.bi.1 (MvPolynomial.funext fun x => ?_), (D' u0)⁻¹, fun k => ?_⟩, (key a).1 h1, (key b).1 h2⟩
    · have := (c.ze (x ∘ Sum.inl) (x ∘ Sum.inr)).2 ⟨f, 0, W, (key _).2 (by rw [y0, dotProduct_zero]), (key _).2 (by rw [y0, dotProduct_zero])⟩
      simpa [NodalCurveReduction.e2] using this
    · rw [valuation_mul_sub_lt_one_iff_twistedEmbedding hP, map_inv₀, twistedEmbedding_derivation H]
      exact sp k
  · rintro ⟨P, y, ⟨y0, z, hz⟩, h1, h2⟩
    obtain ⟨W, v, hP⟩ := exists_valuationSubring_over_place i 1 P
    obtain ⟨u, -, hu⟩ := exists_ne_zero_un v
    have sp := fun k => (valuation_mul_sub_lt_one_iff_twistedEmbedding hP _ _ _).1 (hz k)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 y0
    have o : W.valuation (twistedEmbedding i 1 z * twistedEmbedding i 1 (ω' k)) = 1 := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨mem_of_valuation_sub_c_lt_one v (sp k), by rw [ev_eq_of_valuation_sub_c_lt_one v (sp k)]; exact hk⟩
    have key : ∀ a : Fin h → Qb p, a ⬝ᵥ y = 0 → DualisingSectionVanishesAt S ((∑ k, a k • (twistedEmbeddingPi i ∘ ω') k) 1 0) 0 W := fun a ha => by
      have := (valuation_sum_lt_one_iff_dotProduct_eq_zero v _ _ a sp).2 ha
      simp only [← mul_smul_comm, ← Finset.mul_sum] at this
      rw [← o, map_mul, map_mul] at this
      rw [zr_iff_valuation_lt_derivation H v hu, ev]
      exact (lt_of_mul_lt_mul_left' this).trans_le (rg 1 W v u hu k)
    exact ⟨1, 0, W, key a h1, key b h2⟩
end
theorem smt_of_tw (hW : SurfaceActionWeightCriterion.SmoothFibreTower) (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : SmoothFibreForms p Y.Q (tp Y.a) (tp Y.b) := by
  intro _ G _ _ r h x S ρ F _ hc k0
  obtain ⟨r0, T, i, h1, h2, h3, h4, h5⟩ := hW p Y S k0
  obtain ⟨t, mt, it⟩ : S.t ∈ (fx (Qb p) T.af ⊤).map i := h2 ▸ (S.curveCondition 0).1
  obtain ⟨D, d⟩ := exists_derivation_apply_eq_one₂ S.tr (isAlgebraic_adjoin_transcendental S.tr)
  obtain ⟨D', d'⟩ := exists_derivation_apply_eq_one T i mt D (by rw [← it] at d; exact d)
  refine ⟨T, t, h1, fun l => ?_⟩
  obtain ⟨ω, c⟩ := (hc l).2
  exact smoothFibreTower_level_of_cz ⟨k0, r0, h1, h2, h3, h4, h5, mt, it, d, d'⟩ (r l) c
theorem smt_of_kt_of_tw : SurfaceActionWeightCriterion.CurveGroupComparison → SurfaceActionWeightCriterion.SmoothFibreTower → ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), SmoothFibreForms p Y.Q (tp Y.a) (tp Y.b) := fun _ => smt_of_tw
end ProPGrothendieck.SurfaceActionLimitTower.J
