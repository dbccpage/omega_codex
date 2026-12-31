import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Part01

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g : ℕ} {S : NodalCurveWithGroup p Q g} {r : Q →* G} (L : NodalLayer S r)

def vertexUnitConst (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1)) : Qb p := algebraMap ℚ_[p] _ (S.u v : ℤ_[p])

theorem vertexUnitConst_ne_zero (v : Fin (S.r + 1)) : vertexUnitConst S v ≠ 0 := by
  simp [vertexUnitConst]

theorem sc_eq_fn_vertexUnitConst_smul (w : L.X.Fn) (f : Q) (v : Fin (S.r + 1)) : L.sc w f v = L.fn (vertexUnitConst S v • w) f v := by
  rw [NodalLayer.sc, NodalLayer.fn, NodalLayer.fn, Pi.smul_apply, map_smul, Algebra.smul_def, vertexUnitConst, ← IsScalarTower.algebraMap_apply]

def scLinearMap : L.X.Fn →ₗ[Qb p] (Q → Fin (S.r + 1) → S.X.Ω) where
  toFun := L.sc
  map_add' a b := by funext f v; simp [NodalLayer.sc, NodalLayer.fn, mul_add]
  map_smul' c a := by funext f v; simp [NodalLayer.sc, NodalLayer.fn]

theorem sc_eq_zero_iff (w : L.X.Fn) (f : Q) (v : Fin (S.r + 1)) : L.sc w f v = 0 ↔ w (L.cm f v) = 0 := by
  simp [sc_eq_fn_vertexUnitConst_smul, NodalLayer.fn, vertexUnitConst_ne_zero]

theorem scLinearMap_injective : Function.Injective (scLinearMap L) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => funext fun a => ?_
  obtain ⟨f, v, rfl⟩ := L.sur a
  exact (sc_eq_zero_iff L w f v).mp (congrFun (congrFun hw f) v)

theorem sum_smul_sc_eq_sc_sum {h : ℕ} (ω : Fin h → L.X.Fn) (a : Fin h → Qb p) : ∑ i, a i • (L.sc ∘ ω) i = L.sc (∑ i, a i • ω i) := by
  change _ = scLinearMap L _
  simp only [map_sum, map_smul]
  rfl

theorem mem_span_range_sc_iff {h : ℕ} (ω : Fin h → L.X.Fn) (H) : H ∈ Submodule.span (Qb p) (Set.range (L.sc ∘ ω)) ↔ ∃ w ∈ Submodule.span (Qb p) (Set.range ω), L.sc w = H := by
  change H ∈ Submodule.span (Qb p) (Set.range (scLinearMap L ∘ ω)) ↔ _
  rw [Set.range_comp, Submodule.span_image]
  rfl

theorem lf_comp_mul_left {H} (hH : S.IsLayerDualisingSection r.ker H) (q : Q) : S.IsLayerDualisingSection r.ker fun f => H (q * f) := by
  refine ⟨fun f v => ⟨fun o ho => ?_, fun s hs => ?_, (hH.1 (q * f) v).2.2⟩, fun f i => ?_⟩
  · have := (hH.1 (q * f) v).1 _ (r.normal_ker.conj_mem o ho q)
    simpa [mul_assoc] using this
  · simpa [mul_assoc] using (hH.1 (q * f) v).2.1 s hs
  · simpa [NodalCurveWithGroup.rs, mul_assoc] using hH.2 (q * f) i
end

theorem nodalLayerChowForm_of_layerForms : SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → DualisingSheafSections → ReductionCombinedStatement → FormUniquenessStatement → PencilStatement → GraphSumStatement → ChowFormExists₂ → DeepLayerStatement → NodalLayerPointsFunctions → NodalLayerDegrees → NodalLayerForms → NodalLayerChowForm := by
  intro _ _ hG hA hU hP hS hC hD d1 d2 d3 p _ _ Q G _ _ _ _ _ _ _ g h r x hQ ly S L
  obtain ⟨su, -, -, pt⟩ := d1 p Q G g h r x hQ ly S L
  have ad := (d2 p Q G g h r x hQ ly S L).1
  obtain ⟨lf, zr⟩ := d3 p Q G g h r x hQ ly S L
  have h2 : 2 ≤ h := by have := ly.2.2.2.2.2.2.2.2.1; omega
  have cq := (hD (Qb p) p L.X G L.A ad.1 (ad.2.2.1 ▸ ly.2.2.2.2)).1
  have ev : ∀ w ∈ L.X.W, ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.X.ev V (L.sc w f v) = vertexUnitConst S v * NodalCurve.ev w (L.pt f v V) := fun w hw f v V hV => by
    have hm := (regular_and_zr_iff_ev_eq_zero ad ((pt f v V hV.1).2.2.2.2.1.mpr hV) hw).1
    rw [sc_eq_fn_vertexUnitConst_smul, ← (pt f v V hV.1).2.2.2.2.2 _ ((L.pl f v V hV.1 _).mp (smul_mem_place _ _ hm))]
    exact place_ev_smul _ _ hm
  refine ⟨fun ω F bs ch => ?_, fun ω' ρ F cz => ?_⟩
  · have ac : ∀ q w, L.sc (L.A.F (r q) w) = fun f => L.sc w (q⁻¹ * f) := fun q w => by
      funext f v
      simp only [NodalLayer.sc, NodalLayer.fn, L.ac]
    obtain ⟨ρ, hρ⟩ := exists_matrix_rep_of_span_stable (fun γ => ((L.A.F γ).restrictScalars (Qb p)).toLinearMap) (fun w => by simp) (fun a b w => by simp) bs.1 fun γ i => by
      obtain ⟨q, rfl⟩ := ly.1 γ
      have h1 : ω i ∈ L.X.W := bs.2 ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨w, hw, e⟩ := (lf _).mp (lf_comp_mul_left ((lf _).mpr ⟨_, h1, rfl⟩) q⁻¹)
      obtain rfl : w = L.A.F (r q) (ω i) := scLinearMap_injective L (e.trans (ac q _).symm)
      exact bs.2.ge hw
    refine ⟨ρ, bs.1.map' (scLinearMap L) (LinearMap.ker_eq_bot.mpr (scLinearMap_injective L)), fun H => ?_, fun q i f => ?_, ch.1, fun a b => ?_, fun a f v W h0 hW => ?_⟩
    · rw [lf, mem_span_range_sc_iff, ← bs.2]; rfl
    · have := congrFun (ac q (ω i)) f
      rw [show L.A.F (r q) (ω i) = _ from hρ (r q) i, ← sum_smul_sc_eq_sc_sum, Finset.sum_apply] at this
      exact this.symm
    · rw [ch.2.1, sum_smul_sc_eq_sc_sum, sum_smul_sc_eq_sc_sum]
      constructor
      · rintro ⟨z, h1, h2⟩
        obtain ⟨f, v, V, hV, rfl⟩ := su z
        exact ⟨f, v, V, (zr _ f v V hV).1.mp h1, (zr _ f v V hV).1.mp h2⟩
      · rintro ⟨f, v, V, h1, h2⟩
        exact ⟨_, (zr _ f v V h1.1).1.mpr h1, (zr _ f v V h1.1).1.mpr h2⟩
    · simp only [sum_smul_sc_eq_sc_sum] at h0 hW ⊢
      obtain ⟨c, hc⟩ := isProductFormOffBranch_of_chowForm hA ad h2 bs ch a (fun l => L.pt (f l) (v l) (W l)) (fun m l e => by
          obtain ⟨e1, s, hs, e2, e3⟩ := ((pt _ _ _ (hW m).1.1).2.2.1 _ _ _ (hW l).1.1).mp e
          rw [e1] at hs e2
          exact (hW l).2.2 m e1 s hs e2 e3)
        (fun y => by obtain ⟨f, v, rfl⟩ := L.sur y; exact mt (sc_eq_zero_iff L _ f v).mpr (h0 f v))
        fun l => ⟨(pt _ _ _ (hW l).1.1).2.2.2.2.1.mpr (hW l).1, by
          have := (hW l).2.1
          rw [ev _ (sum_smul_basis_mem_forms bs a) _ _ _ (hW l).1] at this
          exact (mul_eq_zero.mp this).resolve_left (vertexUnitConst_ne_zero _)⟩
      refine ⟨c / ∏ l, vertexUnitConst S (v l), fun b => ?_⟩
      have := Finset.prod_ne_zero_iff.mpr fun l (_ : l ∈ Finset.univ) => vertexUnitConst_ne_zero (S := S) (v l)
      rw [hc, Finset.prod_congr rfl fun l _ => ev _ (sum_smul_basis_mem_forms bs b) _ _ _ (hW l).1, Finset.prod_mul_distrib]
      field_simp
  · choose ω hω e using fun i => (lf _).mp ((cz.sp _).mpr (Submodule.subset_span (Set.mem_range_self i)))
    obtain rfl : ω' = L.sc ∘ ω := (funext e).symm
    have bs : NodalCurve.FormTupleCondition ω := by
      refine ⟨cz.li.of_comp (scLinearMap L), Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
      · rw [← (hG _ L.X).1]
        exact Submodule.span_mono (Set.range_subset_iff.mpr hω) hw
      · obtain ⟨w', hw', e⟩ := (mem_span_range_sc_iff L ω _).mp ((cz.sp _).mp ((lf _).mpr ⟨w, hw, rfl⟩))
        exact scLinearMap_injective L e ▸ hw'
    refine ⟨ω, rfl, bs, dc6_ch hG hA hU hP hS hC ad cq h2 bs cz.bi fun a z zi h0 hz => ?_⟩
    choose f v W hW e using fun l => su (z l)
    have hP := fun l => (pt (f l) (v l) (W l) (hW l)).2.2.2.2.1.mp (e l ▸ (hz l).1)
    obtain ⟨c, hc⟩ := cz.pr a f v W (fun f v => by rw [sum_smul_sc_eq_sc_sum]; exact mt (sc_eq_zero_iff L _ f v).mp (h0 _)) fun l =>
      ⟨hP l, by rw [sum_smul_sc_eq_sc_sum, ev _ (sum_smul_basis_mem_forms bs a) _ _ _ (hP l), e, (hz l).2, mul_zero], fun m e1 s hs e2 e3 => zi (by
        rw [← e, ← e]
        exact ((pt _ _ _ (hW m)).2.2.1 _ _ _ (hW l)).mpr ⟨e1, s, e1 ▸ hs, e1 ▸ e2, e3⟩)⟩
    refine ⟨c * ∏ l, vertexUnitConst S (v l), fun b => ?_⟩
    rw [hc, sum_smul_sc_eq_sc_sum, Finset.prod_congr rfl fun l _ => ev _ (sum_smul_basis_mem_forms bs b) _ _ _ (hP l), Finset.prod_mul_distrib, mul_assoc]
    simp only [e]
end ProPGrothendieck.NodalCurveReduction
