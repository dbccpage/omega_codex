import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalRings.HolomorphicFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC]

theorem ne_of_res {g : PS 1 CC} (hg : res g ≠ 0) : g ≠ 0 := by
  rintro rfl; exact hg (map_zero resRingHom)

def localisationAtXZero (H : Subring (PS 1 CC)) : Subring (LeafSeriesFractionField 1 CC) where
  carrier := {x | ∃ f ∈ H, ∃ g ∈ H, res g ≠ 0 ∧ x * ik g = ik f}
  mul_mem' := by
    rintro x y ⟨f, hf, g, hg, h0, e⟩ ⟨f', hf', g', hg', h0', e'⟩
    refine ⟨f * f', H.mul_mem hf hf', g * g', H.mul_mem hg hg', res_mul_ne h0 h0', ?_⟩
    rw [map_mul, map_mul, ← e, ← e']; ring
  one_mem' := ⟨1, H.one_mem, 1, H.one_mem, res_one_ne, one_mul _⟩
  add_mem' := by
    rintro x y ⟨f, hf, g, hg, h0, e⟩ ⟨f', hf', g', hg', h0', e'⟩
    refine ⟨f * g' + f' * g, H.add_mem (H.mul_mem hf hg') (H.mul_mem hf' hg), g * g', H.mul_mem hg hg',
      res_mul_ne h0 h0', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring
  zero_mem' := ⟨0, H.zero_mem, 1, H.one_mem, res_one_ne, by rw [zero_mul, map_zero]⟩
  neg_mem' := by
    rintro x ⟨f, hf, g, hg, h0, e⟩
    exact ⟨-f, H.neg_mem hf, g, hg, h0, by rw [map_neg, ← e, neg_mul]⟩

theorem mem_localisationAtXZero {H : Subring (PS 1 CC)} {x : LeafSeriesFractionField 1 CC} :
    x ∈ localisationAtXZero H ↔ ∃ f ∈ H, ∃ g ∈ H, res g ≠ 0 ∧ x * ik g = ik f := Iff.rfl

theorem coe_localisationAtXZero_top : ((localisationAtXZero (⊤ : Subring (PS 1 CC))) : Set (LeafSeriesFractionField 1 CC)) = FormalLocalRing CC := by
  ext x
  exact ⟨fun ⟨f, _, g, _, h⟩ => ⟨f, g, h⟩, fun ⟨f, g, h⟩ => ⟨f, trivial, g, trivial, h⟩⟩

theorem res_num {x y : LeafSeriesFractionField 1 CC} {f g : PS 1 CC} (e : x * ik g = ik f) (hy : y ∈ FormalLocalRing CC)
    (hx : x = sK 1 CC * y) : res f = 0 := by
  obtain ⟨F, G, hG, e'⟩ := hy
  have h1 : f * G = X 0 * (F * g) := toFraction_injective₂ (by
    rw [map_mul, map_mul, map_mul, ← e, ← e', hx, fractionCoord_eq_algebraMap_X]; ring)
  have h2 := congrArg res h1
  rw [res_powerSeries_mul, res_powerSeries_mul, res_X0, zero_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_right hG

theorem exists_eq_sK_mul_of_hasLocalQuotientByX {H : Subring (PS 1 CC)} {x : LeafSeriesFractionField 1 CC} {f g : PS 1 CC} (hf : hasLocalQuotientByX H f) (hg : g ∈ H)
    (h0 : res g ≠ 0) (e : x * ik g = ik f) : ∃ y ∈ localisationAtXZero H, x = sK 1 CC * y := by
  obtain ⟨D, hD, hD0, u, hu, e'⟩ := hf
  have hs : sK 1 CC ≠ 0 := fractionCoord_ne_zero
  refine ⟨(sK 1 CC)⁻¹ * x, ⟨u, hu, g * D, H.mul_mem hg hD, res_mul_ne h0 hD0, ?_⟩,
    by rw [mul_inv_cancel_left₀ hs]⟩
  have h1 : (ik f : LeafSeriesFractionField 1 CC) * ik D = sK 1 CC * ik u := by rw [fractionCoord_eq_algebraMap_X, ← map_mul, ← map_mul, e']
  rw [map_mul, mul_assoc, ← mul_assoc x, e, h1, inv_mul_cancel_left₀ hs]

theorem euler_mem_localRing {H : Subring (PS 1 CC)} (w : Fin 2 → ℤ) (hE : ∀ f ∈ H, WeightedEulerOperator (m := 1) w f ∈ H) {x : LeafSeriesFractionField 1 CC}
    (hx : x ∈ localisationAtXZero H) : EulerDerivationFractionField (m := 1) w x ∈ localisationAtXZero H := by
  obtain ⟨f, hf, g, hg, h0, e⟩ := hx
  have hg0 := ne_of_res h0
  refine ⟨WeightedEulerOperator (m := 1) w f * g - f * WeightedEulerOperator (m := 1) w g, H.sub_mem (H.mul_mem (hE f hf) hg) (H.mul_mem hf (hE g hg)),
    g * g, H.mul_mem hg hg, res_mul_ne h0 h0, ?_⟩
  rw [fractionEuler_eq_quotient_rule (m := 1) w x f g hg0 e, map_sub, map_mul, map_mul, map_mul, ← sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (toFraction_ne_zero hg0))]

theorem sK_pow (N : ℕ) : sK 1 CC ^ N = ik (X 0 ^ N) := by rw [fractionCoord_eq_algebraMap_X, map_pow]

theorem formalLocalRing_krull_intersection (x : LeafSeriesFractionField 1 CC) (hx : ∀ N : ℕ, ∃ y ∈ FormalLocalRing CC, x = sK 1 CC ^ N * y) : x = 0 := by
  obtain ⟨f, g, hg, e⟩ := exists_ne_zero_mul_eq_of_fractionField x
  have hf : f = 0 := eq_zero_of_forall_X_pow_dvd₂ fun N => by
    obtain ⟨y, ⟨F, G, hG, e'⟩, hy⟩ := hx N
    refine pow_dvd_of hG N f ⟨F * g, toFraction_injective₂ ?_⟩
    rw [map_mul, map_mul, map_mul, ← e, ← e', hy, sK_pow]; ring
  rw [hf, map_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (toFraction_ne_zero hg)

theorem exists_eq_sK_zpow_mul_unit (x : LeafSeriesFractionField 1 CC) (hx : x ≠ 0) :
    ∃ (e : ℤ) (y : LeafSeriesFractionField 1 CC), y ∈ FormalLocalRing CC ∧ y⁻¹ ∈ FormalLocalRing CC ∧ x = sK 1 CC ^ e * y := by
  obtain ⟨f, g, hg, e⟩ := exists_ne_zero_mul_eq_of_fractionField x
  have hf : f ≠ 0 := by
    rintro rfl; rw [map_zero] at e; exact mul_ne_zero hx (toFraction_ne_zero hg) e
  obtain ⟨a, f', rfl, hf'⟩ := exists_eq_X_pow_mul_res_ne_zero hf
  obtain ⟨b, g', rfl, hg'⟩ := exists_eq_X_pow_mul_res_ne_zero hg
  have h1 : (ik f' : LeafSeriesFractionField 1 CC) ≠ 0 := toFraction_ne_zero (ne_of_res hf')
  have h2 : (ik g' : LeafSeriesFractionField 1 CC) ≠ 0 := toFraction_ne_zero (ne_of_res hg')
  have hs : sK 1 CC ≠ 0 := fractionCoord_ne_zero
  refine ⟨(a : ℤ) - b, ik f' / ik g', ⟨f', g', hg', div_mul_cancel₀ _ h2⟩,
    ⟨g', f', hf', by rw [inv_div, div_mul_cancel₀ _ h1]⟩, ?_⟩
  rw [map_mul, map_mul, ← sK_pow, ← sK_pow] at e
  rw [zpow_sub₀ hs, zpow_natCast, zpow_natCast, div_mul_div_comm, ← e,
    mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ hs) h2)]

theorem exists_eq_ik_of_sK_pow_mul_eq (x : LeafSeriesFractionField 1 CC) (hx : x ∈ FormalLocalRing CC) (N : ℕ) (a : PS 1 CC) (e : sK 1 CC ^ N * x = ik a) :
    ∃ a' : PS 1 CC, x = ik a' := by
  obtain ⟨f, g, hg, e'⟩ := hx
  obtain ⟨a', rfl⟩ : X 0 ^ N ∣ a := pow_dvd_of hg N a ⟨f, toFraction_injective₂ (by
    rw [map_mul, map_mul, ← e, ← e', sK_pow]; ring)⟩
  rw [map_mul, ← sK_pow] at e
  exact ⟨a', mul_left_cancel₀ (pow_ne_zero _ fractionCoord_ne_zero) e⟩

theorem res_tw_eq (γ : CC →+* CC) (u : Fin 2 → CC) (f : PS 1 CC) :
    res (tw (m := 1) γ u f) = tw (m := 1) γ ![1, u 1] (res f) := by
  ext I
  rw [coeff_res_eq_ite, coeff_seriesTwist, coeff_seriesTwist, coeff_res_eq_ite, Fin.prod_univ_two, Fin.prod_univ_two]
  split_ifs with hI
  · simp [hI]
  · simp

theorem tw_eq_of_res_eq_self (γ : CC →+* CC) (u : Fin 2 → CC) {f : PS 1 CC} (hf : res f = f) :
    tw (m := 1) γ u f = tw (m := 1) γ ![1, u 1] f := by
  rw [← hf]
  ext I
  rw [coeff_seriesTwist, coeff_seriesTwist, coeff_res_eq_ite, Fin.prod_univ_two, Fin.prod_univ_two]
  split_ifs with hI
  · simp [hI]
  · simp

theorem res_tw_ne (γ : CC →+* CC) {u : Fin 2 → CC} (hu : u 1 ≠ 0) {f : PS 1 CC} (hf : res f ≠ 0) :
    res (tw (m := 1) γ u f) ≠ 0 := by
  rw [res_tw_eq]
  intro h0
  refine hf (MvPowerSeries.ext fun I => ?_)
  have h1 := congrArg (coeff I) h0
  rw [coeff_seriesTwist, LinearMap.map_zero, Fin.prod_univ_two] at h1
  simpa [hu] using h1

theorem tw_tw_eq (γ : CC ≃+* CC) {u : Fin 2 → CC} (hu : ∀ i, u i ≠ 0) (f : PS 1 CC) :
    tw (m := 1) (γ : CC →+* CC) u (tw (m := 1) (γ.symm : CC →+* CC) (fun i => γ.symm (u i)⁻¹) f) = f := by
  ext I
  rw [coeff_seriesTwist, coeff_seriesTwist, Fin.prod_univ_two, Fin.prod_univ_two]
  have h0 := hu 0
  have h1 := hu 1
  simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, inv_pow]
  field_simp

theorem holomorphicLocalRing_map_O {H : Subring (PS 1 CC)} (γ : CC →+* CC) {u : Fin 2 → CC} (hu : u 1 ≠ 0)
    (hH : ∀ f ∈ H, tw (m := 1) γ u f ∈ H) (G : LeafSeriesFractionField 1 CC ≃+* LeafSeriesFractionField 1 CC)
    (hG : ∀ g, G (ik g) = ik (tw (m := 1) γ u g)) {x : LeafSeriesFractionField 1 CC} (hx : x ∈ localisationAtXZero H) : G x ∈ localisationAtXZero H := by
  obtain ⟨f, hf, g, hg, h0, e⟩ := hx
  exact ⟨_, hH f hf, _, hH g hg, res_tw_ne γ hu h0, by rw [← hG, ← hG, ← map_mul, e]⟩

end
end AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
