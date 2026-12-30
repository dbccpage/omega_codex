import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.TwistExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J Classical
open scoped Pointwise Matrix IntermediateField
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {S : NodalCurveWithGroup p Y.Q Y.g} {T : BranchedGaloisCover (Qb p) Y.Q} {i : T.KK →ₐ[Qb p] S.X.Ω}
  {t : T.KK} {D : Derivation (Qb p) S.X.Ω S.X.Ω} {D' : Derivation (Qb p) T.KK T.KK} (H : isSmoothFibreTower i t D D')
include H
theorem subfieldGluing_lev {G : Type} [Group G] (r : Y.Q →* G) {h : ℕ} {ω ρ F} (c : IsLayerChowData (h := h) S r ω ρ F) : ∃ ω', ω = twistedEmbeddingPi i ∘ ω' ∧ C.SpansRegularForms T r ω' t ∧ IsLinearSystemWithForm T r ω' ρ F := by
  have hω := fun k => (c.sp (ω k)).2 (Submodule.subset_span ⟨k, rfl⟩)
  choose ω' e using fun k => exists_twistedEmbeddingPi_eq_of_lf H (hω k)
  obtain rfl : ω = twistedEmbeddingPi i ∘ ω' := (funext e).symm
  have ev : ∀ (a : Fin h → Qb p) f v, (∑ k, a k • (twistedEmbeddingPi i ∘ ω') k) f v = ∑ k, a k • twistedEmbedding i f (ω' k) := fun a f v => by
    simp [Finset.sum_apply, twistedEmbeddingPi_apply]
  have rg : ∀ f W, IsPlaceTrivialOnConstants ℚ_[p] W → ∀ u, IsUniformiserIn S.X (S.M 0) W u → ∀ k, W.valuation (twistedEmbedding i f (ω' k)) ≤ W.valuation (D u) := fun f W v u hu k =>
    (local_conditions_iff_valuation_le_derivation H (twistedEmbedding_mem_fieldRange i f _)).1 ((hω k).1 f 0).2.2 W v u hu
  refine ⟨ω', rfl, ⟨H.mt, D', H.d', fun z => ?_⟩, c.li.of_comp _, fun q k => i.injective ?_, fun a b => (c.ze a b).trans ⟨?_, ?_⟩⟩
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
theorem subfieldGluing_mono {G G' : Type} [Group G] [Group G'] {r : Y.Q →* G} {r' : Y.Q →* G'} {h h' : ℕ} {w : Fin h → T.KK} {w' : Fin h' → T.KK} {ρ F ρ' F'}
    (c : IsLayerChowData (h := h) S r (twistedEmbeddingPi i ∘ w) ρ F) (c' : IsLayerChowData (h := h') S r' (twistedEmbeddingPi i ∘ w') ρ' F') (l : r'.ker ≤ r.ker) (k : Fin h) : w k ∈ Submodule.span (Qb p) (Set.range w') := by
  have a := (lf_twistedEmbeddingPi_iff H _ _).1 ((c.sp _).2 (Submodule.subset_span ⟨k, rfl⟩))
  have b := (c'.sp _).1 ((lf_twistedEmbeddingPi_iff H _ _).2 ⟨one_le T l a.1, a.2⟩)
  rwa [Set.range_comp, Submodule.apply_mem_span_image_iff_mem_span (twistedEmbeddingPi_injective i)] at b
end
section
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
omit [Algebra k Ω] in
theorem ringHom_ext_on_adjoin {A : Set K} {L : IntermediateField k K} (hL : L = IntermediateField.adjoin k A) (φ ψ : L →+* Ω) (c : ∀ a : k, φ (algebraMap k _ a) = ψ (algebraMap k _ a))
    (g : ∀ z : L, z.1 ∈ A → φ z = ψ z) (z : L) : φ z = ψ z := by
  subst hL
  obtain ⟨z, hz⟩ := z
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact g _ hx
  | algebraMap a => exact c a
  | add x y hx hy a b => exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) a b).trans (map_add ψ ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | mul x y hx hy a b => exact (map_mul φ ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· * ·) a b).trans (map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | inv x hx a => exact (map_inv₀ φ ⟨x, hx⟩).trans ((congrArg (·⁻¹) a).trans (map_inv₀ ψ ⟨x, hx⟩).symm)
theorem exists_algHom_of_exhausting_subfields (L : ℕ → IntermediateField k K) (θ : ∀ l, L l →ₐ[k] Ω) (h3 : ∀ z, ∀ᶠ m in atTop, z ∈ L m)
    (h2 : ∀ l, ∀ᶠ m in atTop, ∀ (z : L l) (y : L m), y.1 = z.1 → θ m y = θ l z) : ∃ τ : K →ₐ[k] Ω, ∀ l (z : L l), τ z = θ l z := by
  have h4 : ∀ z, ∃ w, ∀ l h, θ l ⟨z, h⟩ = w := fun z => by
    obtain ⟨l, e⟩ := (h3 z).exists
    refine ⟨θ l ⟨z, e⟩, fun l' e' => ?_⟩
    obtain ⟨m, a, b, c⟩ := ((h3 z).and ((h2 l).and (h2 l'))).exists
    exact (c _ ⟨z, a⟩ rfl).symm.trans (b _ ⟨z, a⟩ rfl)
  choose t ht using h4
  have hc : ∀ c, t (algebraMap k _ c) = algebraMap k _ c := fun c => (ht _ 0 ((L 0).algebraMap_mem c)).symm.trans ((θ 0).commutes c)
  refine ⟨{ toFun := t
            map_one' := by simpa using hc 1
            map_zero' := by simpa using hc 0
            map_mul' := fun x y => ?_
            map_add' := fun x y => ?_
            commutes' := hc }, fun l z => (ht z l z.2).symm⟩
  · obtain ⟨m, hx, hy⟩ := ((h3 x).and (h3 y)).exists
    rw [← ht x m hx, ← ht y m hy, ← ht _ m (mul_mem hx hy)]
    exact map_mul (θ m) ⟨x, hx⟩ ⟨y, hy⟩
  · obtain ⟨m, hx, hy⟩ := ((h3 x).and (h3 y)).exists
    show t _ = t _ + t _
    rw [← ht x m hx, ← ht y m hy, ← ht _ m (add_mem hx hy)]
    exact map_add (θ m) ⟨x, hx⟩ ⟨y, hy⟩
end
theorem glued_fieldMap_equivariant {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] {h : ℕ → ℕ} (w : ∀ l, Fin (h l) → K)
    (L : ℕ → IntermediateField k K) (hL : ∀ l, L l = IntermediateField.adjoin k {z | ∃ i j, z = w l i / w l j})
    (γ : K →ₗ[k] Ω) (θ : ∀ l, L l →ₐ[k] Ω) (hθ : ∀ l (a b : Fin (h l) → k) (z : L l), z.1 = (∑ i, a i • w l i) / ∑ i, b i • w l i → θ l z = (∑ i, a i • γ (w l i)) / ∑ i, b i • γ (w l i))
    (h3 : ∀ z, ∀ᶠ m in atTop, z ∈ L m) (h2 : ∀ l, ∀ᶠ m in atTop, L l ≤ L m ∧ ∀ j, w l j ∈ Submodule.span k (Set.range (w m))) :
    ∃ τ : K →ₐ[k] Ω, ∀ (s : Ω →+* Ω) (q : K →+* K), (∀ a, q (algebraMap k K a) = algebraMap k K a) → (∀ a, s (algebraMap k Ω a) = algebraMap k Ω a) → (∀ l, ∀ z ∈ L l, q z ∈ L l) →
      (∀ l j, ∃ a : Fin (h l) → k, q (w l j) = ∑ i, a i • w l i ∧ s (γ (w l j)) = ∑ i, a i • γ (w l i)) → ∀ z, s (τ z) = τ (q z) := by
  have hθ' : ∀ l, ∀ a ∈ Submodule.span k (Set.range (w l)), ∀ b ∈ Submodule.span k (Set.range (w l)), ∀ z : L l, z.1 = a / b → θ l z = γ a / γ b := by
    intro l a ha b hb z hz
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hb
    simpa only [map_sum, map_smul] using hθ l a b z hz
  have sb : ∀ l j, w l j ∈ Submodule.span k (Set.range (w l)) := fun l j => Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_algHom_of_exhausting_subfields L θ h3 fun l => by
    filter_upwards [h2 l] with m ⟨le, mo⟩ z y hy
    rw [show y = IntermediateField.inclusion le z from Subtype.ext hy]
    refine ringHom_ext_on_adjoin (hL l) ((θ m).comp (IntermediateField.inclusion le)).toRingHom (θ l).toRingHom
      (fun a => (((θ m).comp (IntermediateField.inclusion le)).commutes a).trans ((θ l).commutes a).symm) ?_ z
    rintro z ⟨a, b, hz⟩
    exact (hθ' m _ (mo a) _ (mo b) _ hz).trans (hθ' l _ (sb _ a) _ (sb _ b) _ hz).symm
  refine ⟨τ, fun s q hc hs hq hw z => ?_⟩
  obtain ⟨l, m⟩ := (h3 z).exists
  refine ringHom_ext_on_adjoin (hL l) (s.comp (τ.comp (L l).val).toRingHom) (τ.toRingHom.comp (q.comp (L l).val.toRingHom)) (fun a => ?_) ?_ ⟨z, m⟩
  · show s (τ (algebraMap _ _ a)) = τ (q (algebraMap _ _ a))
    rw [hc, τ.commutes, hs]
  · rintro z ⟨a, b, hz⟩
    show s (τ z) = τ (q z)
    obtain ⟨u, u1, u2⟩ := hw l a
    obtain ⟨v, v1, v2⟩ := hw l b
    rw [hτ l z, hτ l ⟨_, hq l _ z.2⟩, hθ' l _ (sb _ a) _ (sb _ b) _ hz, map_div₀, u2, v2]
    exact (hθ l _ _ _ (by rw [← u1, ← v1, ← map_div₀, ← hz])).symm
end ProPGrothendieck.HyperbolicCurves
