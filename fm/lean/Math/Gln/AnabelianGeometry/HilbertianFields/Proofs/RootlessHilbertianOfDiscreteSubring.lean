import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter Topology

theorem DiscreteSubring.isIntegral_of_isIntegral_range {R K : Type} [CommRing R] [Field K] [Algebra R K] (hi : Function.Injective (algebraMap R K)) (z : K)
    (hz : IsIntegral (algebraMap R K).range z) : IsIntegral R z := by
  let e : R ≃+* (algebraMap R K).range := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hi (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  have h := IsIntegral.map_of_comp_eq (e.symm : (algebraMap R K).range →+* R) (RingHom.id K) (by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    have h1 : (e.symm : (algebraMap R K).range →+* R) (e b) = b := e.symm_apply_apply b
    simp only [RingHom.comp_apply, RingHom.id_apply, h1]
    rfl) hz
  simpa using h

theorem rootlessHilbertianOfDiscreteSubring_of_liouvilleBound (hL : HilbertianFields.RootlessHilbertianOfLiouvilleBound) (hD : HilbertianFields.RootSpanCommonDenominator) : HilbertianFields.RootlessHilbertianOfDiscreteSubring := by
  intro R K _ _ _ _ _ _ v h1 ⟨r, hr⟩
  set ρ : K := algebraMap R K r with hρ
  have hv0 : 0 < v ρ := lt_trans one_pos hr
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv0
    exact lt_irrefl _ hv0
  have hvt : ∀ j : ℕ, v (1 / ρ ^ j) = (v ρ)⁻¹ ^ j := by
    intro j
    rw [map_div₀, map_one, map_pow, one_div, inv_pow]
  have hlim : Tendsto (fun j : ℕ => (v ρ)⁻¹ ^ j) (hyperfilter ℕ) (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hv0.le) (inv_lt_one_of_one_lt₀ hr)
    exact h.mono_left (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  refine hL ℕ K Unit (hyperfilter ℕ) (fun j => 1 / ρ ^ j) (fun _ => v) (fun j => one_div_ne_zero (pow_ne_zero _ hρ0))
    (fun _ => by simpa only [hvt] using hlim) fun g => ⟨g + 1, fun Δ hΔ hB => ?_⟩
  obtain ⟨B, hB⟩ := hB ()
  obtain ⟨d, -, hd0, hd⟩ := hD ℕ K (algebraMap R K).range (hyperfilter ℕ) (fun _ => 1) (fun j => ρ ^ j) g
    (fun z => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩)
    (fun j => ⟨one_mem _, pow_mem (show ρ ∈ (algebraMap R K).range from ⟨r, rfl⟩) _, pow_ne_zero _ hρ0⟩) Δ hΔ
  have hsm : ∀ᶠ j : ℕ in hyperfilter ℕ, v d * B * (v ρ)⁻¹ ^ j < 1 := by
    have h := hlim.const_mul (v d * B)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  filter_upwards [hB, hd, hsm] with j hj1 hj2 hj3
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1 (DiscreteSubring.isIntegral_of_isIntegral_range (IsFractionRing.injective R K) _ hj2)
  have hlt : v (algebraMap R K s) < 1 := by
    refine lt_of_le_of_lt ?_ hj3
    rw [hs, map_mul, map_mul, map_pow, map_pow]
    rw [hvt] at hj1
    have hp : 0 < v ρ ^ j := pow_pos hv0 j
    have h2 : v d * (v ρ ^ j) ^ g * v (Δ j) ≤ v d * (v ρ ^ j) ^ g * (B * ((v ρ)⁻¹ ^ j) ^ (g + 1)) :=
      mul_le_mul_of_nonneg_left hj1 (mul_nonneg (v.nonneg d) (pow_pos hp g).le)
    refine h2.trans (le_of_eq ?_)
    rw [inv_pow, inv_pow]
    field_simp
    ring
  have hs0 : s = 0 := by
    by_contra h
    exact absurd (h1 s h) (not_le.2 hlt)
  rw [hs0, map_zero] at hs
  rcases mul_eq_zero.1 hs.symm with h | h
  · exact absurd h (mul_ne_zero hd0 (pow_ne_zero _ (pow_ne_zero _ hρ0)))
  · exact h

end HilbertianFields.HilbertianProofs
