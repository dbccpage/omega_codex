import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise Classical
theorem dc3_of_dc1_sd3 : FunctionAndNormValues₂ → EmbeddedFunctionFieldPlaces → VertexFunctionFields → RamificationIndexEqStabilizerIndex → OrdResidueByLogDeriv → NodalLayerPointsFunctions → CoverLayerFormsCriterion → NodalLayerForms := by
  intro _ hA hB hC hD h1 h3 p _ _ Q G _ _ _ _ _ _ _ g h r x hU hL S L
  refine ⟨h3 p Q G g h r x hU hL S L, fun w f v V hV => ?_⟩
  obtain ⟨-, -, -, d1⟩ := h1 p Q G g h r x hU hL S L
  obtain ⟨e0, -, -, nd, -, -⟩ := d1 f v V hV
  obtain ⟨P, hP, eP⟩ := L.exists_place_over_layer_point hV e0
  rw [eP] at nd ⊢
  obtain ⟨⟨M, e, ex, er, -⟩, -, hk, -⟩ := hB p Q G g h r x hU hL S v
  obtain ⟨-, -, -, ⟨D0, hD0⟩, a5, -, a7⟩ := hA p S.X _ (L.em f v)
  obtain ⟨-, -, vl, ⟨t, ht⟩, a8⟩ := a7 V P hV hP
  rw [L.tx] at hD0 a5
  obtain ⟨u1, hu1, u10⟩ : ∃ u, IsUniformiserIn S.X (S.M v) V u ∧ V.valuation u ≠ 0 := by
    obtain ⟨b1, -, -, -, -, -, b7⟩ := hA p S.X M e
    obtain ⟨R, hR, -⟩ := b1 V hV
    obtain ⟨-, -, -, ⟨s, hs⟩, b8⟩ := b7 V R hV hR
    exact ⟨e s, er ▸ (b8 s).1.1 hs, ((b8 s).2 hs).1⟩
  have sub : (S.M v : Set S.X.Ω) ⊆ Set.range (L.em f v) := fun z hz => (L.rng f v z).2 fun s hs => (mem_fixingSubgroup_iff _).1 hs.1 z hz
  have eqv : P.1.valuation.IsEquiv (V.valuation.comap (L.em f v).toRingHom) := vl
  have c1 : V.valuation (algebraMap ℚ_[p] S.X.Ω (S.u v : ℤ_[p])) = 1 := by
    have a0 : V.valuation (algebraMap ℚ_[p] S.X.Ω (S.u v : ℤ_[p])) ≠ 0 := by simp
    have a2 := (V.valuation_le_one_iff _).2 (hV.2 _ (isAlgebraic_algebraMap (A := S.X.Ω) ((S.u v : ℤ_[p]) : ℚ_[p])⁻¹))
    rw [map_inv₀, map_inv₀] at a2
    exact le_antisymm ((V.valuation_le_one_iff _).2 (hV.2 _ (isAlgebraic_algebraMap _))) ((inv_le_one₀ (zero_lt_iff.2 a0)).1 a2)
  have key : ∀ u (D : Derivation (Qb p) S.X.Ω S.X.Ω), D S.t = 1 → IsUniformiserIn S.X (S.M v) V u → V.valuation (D u) ≠ 0 ∧ ∃ y, (y = 0 ↔ w (L.cm f v) = 0) ∧ (y ≠ 0 → NodalCurve.lo w ⟨_, P⟩ = ord P y) ∧
      V.valuation ((if S.IsMarkedPlaceAtVertex v V then u else 1) * L.sc w f v) = V.valuation (L.em f v y) * V.valuation (D u) := by
    intro u D hD1 hu
    obtain ⟨u0, rfl⟩ := sub hu.1
    have n0 : u0 ≠ 0 := fun c => u10 (le_zero_iff.1 (by simpa [c] using hu.2.2 _ hu1.1 hu1.2.1))
    have o0 : 0 < ord P u0 := ((valuation_lt_one_iff_ord_pos₂ P u0).1 (eqv.lt_one_iff_lt_one.2 hu.2.1)).resolve_left n0
    obtain ⟨x0, s1⟩ := hD _ _ P u0 o0.ne'
    have x1 : L.em f v (dx (Qb p) _ u0) ≠ 0 := by simpa using x0
    rw [← a5 D hD1]
    refine ⟨by simpa using x0, (if S.IsMarkedPlaceAtVertex v V then u0 else 1) * w _ / dx (Qb p) _ u0, ?_, fun y0 => ?_, ?_⟩
    · split_ifs <;> simp [x0, n0]
    · have w0 : w (L.cm f v) ≠ 0 := fun c => y0 (by simp [c])
      unfold NodalCurve.lo
      by_cases m : S.IsMarkedPlaceAtVertex v V
      · rw [if_pos (nd.2 m), if_pos m]; exact (s1 _).1 w0
      · rw [if_neg (mt nd.1 m), if_neg m, add_zero, one_mul]
        refine ordw_eq_ord_div_dx_uniformizer P ⟨n0, eqv.lt_one_iff_lt_one.2 hu.2.1, fun a ha => (ht.2.2 a ha).trans ((vl _ _).2 ?_)⟩ _
        have := (hC p S.X _ (L.em f v) (S.M v) V _ _ (by rw [L.tx]; exact (S.curveCondition v).1) sub hV hu ((a8 t).1.1 ht)).2
        rw [Subgroup.relIndex_eq_one.2, pow_one] at this
        · exact this.ge
        · exact fun s hs => (mem_fixingSubgroup_iff _).2 fun z hz => (L.rng f v z).1 hz s ⟨hs.1, by rw [hk V hV m s hs.1 hs.2]; exact one_mem _⟩
    · rw [← map_mul, map_div₀, div_mul_cancel₀ _ x1, NodalLayer.sc, NodalLayer.fn, map_mul, map_mul, c1, one_mul, map_mul, map_mul]
      split_ifs <;> simp
  have zr : ∀ u (D : Derivation (Qb p) S.X.Ω S.X.Ω), D S.t = 1 → IsUniformiserIn S.X (S.M v) V u → (NodalCurve.NodalVanishesAt w ⟨_, P⟩ ↔ V.valuation ((if S.IsMarkedPlaceAtVertex v V then u else 1) * L.sc w f v) < V.valuation (D u)) := by
    intro u D a b
    obtain ⟨k0, y, k1, k2, k3⟩ := key u D a b
    rw [k3, mul_lt_iff_lt_one_left (zero_lt_iff.2 k0)]
    refine Iff.trans ?_ (eqv.lt_one_iff_lt_one (x := y))
    rw [valuation_lt_one_iff_ord_pos₂, NodalCurve.NodalVanishesAt, ← k1]
    exact or_congr_right' fun c => by rw [k2 c]
  refine ⟨⟨fun z => ⟨hV, u1, D0, hD0, hu1, (zr _ _ hD0 hu1).1 z⟩, fun ⟨_, u, D, a, b, c⟩ => (zr u D a b).2 c⟩, fun u D a b hw z => ?_⟩
  obtain ⟨k0, y, k1, k2, k3⟩ := key u D a b
  rw [NodalCurve.NodalVanishesAt, not_or] at z
  have y0 : y ≠ 0 := mt k1.1 z.1
  have y1 : V.valuation (L.em f v y) = 1 := by
    refine eqv.eq_one_iff_eq_one.1 (valuation_eq_one_of_ev_ne_zero P ((place_ev_ne_zero_iff P y).2 ⟨y0, ?_⟩))
    have := (hw.1 ⟨_, P⟩).resolve_left z.1
    have z2 := z.2
    rw [k2 y0] at this z2
    omega
  rw [y1, one_mul] at k3
  refine ⟨fun m => by rwa [if_pos m] at k3, or_iff_not_imp_left.2 fun m => by rwa [if_neg m, one_mul] at k3⟩
end ProPGrothendieck.NodalCurveReduction
