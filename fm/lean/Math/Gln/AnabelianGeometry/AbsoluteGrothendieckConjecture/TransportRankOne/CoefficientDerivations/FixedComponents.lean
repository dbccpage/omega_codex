import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.ConvergentProducts

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_expSeries_ringEnd {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (φ : CC →+* CC) (y : CC) :
    PowerSeries.map φ (es y) = es (φ y) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_expSeries_eq_pow_mul_inv_factorial, coeff_expSeries_eq_pow_mul_inv_factorial, map_mul, map_pow, map_div₀, map_one, map_natCast]

theorem conv_map {CC : Type} [NontriviallyNormedField CC] {r : ℝ} (φ : CC →+* CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    {g : PowerSeries CC} (hg : Conv r g) : Conv r (PowerSeries.map φ g) := by
  refine hg.congr fun n => ?_
  rw [PowerSeries.coeff_map, hφ]

theorem convergesOnDisc_neg {CC : Type} [NontriviallyNormedField CC] {r : ℝ} {g : PowerSeries CC} (hg : Conv r g) :
    Conv r (-g) := by
  refine hg.congr fun n => ?_
  rw [map_neg, norm_neg]

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsUltrametricDist CC] {h : ℕ}

theorem convergesOnDisc_sub {r : ℝ} (hr : 0 ≤ r) {f g : PowerSeries CC} (hf : Conv r f) (hg : Conv r g) :
    Conv r (f - g) := by
  rw [sub_eq_add_neg]
  exact convergesOnDisc_add hr hf (convergesOnDisc_neg hg)

theorem discRepresentation_map {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (φ : CC →+* CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (hβ : ∀ a, φ (β a) = β a) {f : PowerSeries CC} {T : Finset (Fin h → ℤ_[p])}
    {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r f T g) :
    Rep β r (PowerSeries.map φ f) T fun a => PowerSeries.map φ (g a) := by
  refine ⟨?_, fun a ha => conv_map φ hφ (hR.2 a ha)⟩
  rw [hR.1, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_expSeries_ringEnd, hβ]

theorem comp_fixed {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (hr : 0 ≤ r) {L1 : Subfield CC}
    (hβ : ∀ a, β a ∈ L1) (hfix : ∀ c : CC, (∀ σ : isometricAutFixing L1, σ.1 c = c) → c ∈ L1)
    {Ξ : Finset (Fin h → ℤ_[p])} (huniq : ∀ g, Rep β r 0 Ξ g → ∀ a ∈ Ξ, g a = 0)
    {u : PowerSeries CC} (hu : u ∈ subfieldCoeffSeries L1) {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r u Ξ g) :
    ∀ a ∈ Ξ, g a ∈ subfieldCoeffSeries L1 := by
  have hσ : ∀ σ : isometricAutFixing L1, ∀ a ∈ Ξ, PowerSeries.map (σ.1 : CC →+* CC) (g a) = g a := by
    intro σ
    set φ : CC →+* CC := (σ.1 : CC ≃+* CC).toRingHom with hφ
    have hRσ : Rep β r (PowerSeries.map φ u) Ξ fun a => PowerSeries.map φ (g a) :=
      discRepresentation_map φ σ.2.1 (fun a => σ.2.2 _ (hβ a)) hR
    have hu' : PowerSeries.map φ u = u := by
      ext n
      rw [PowerSeries.coeff_map]
      exact σ.2.2 _ (hu n)
    rw [hu'] at hRσ
    set gσ : (Fin h → ℤ_[p]) → PowerSeries CC := fun a => PowerSeries.map φ (g a) with hgσ
    have h0 : Rep β r 0 Ξ fun a => g a - gσ a := by
      refine ⟨?_, fun a ha => convergesOnDisc_sub hr (hR.2 a ha) (hRσ.2 a ha)⟩
      have e : u - u = ∑ a ∈ Ξ, es (β a) * g a - ∑ a ∈ Ξ, es (β a) * gσ a := by
        rw [← hR.1, ← hRσ.1]
      rw [sub_self, ← Finset.sum_sub_distrib] at e
      rw [e]
      exact Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm
    intro a ha
    have := huniq _ h0 a ha
    exact (sub_eq_zero.1 this).symm
  intro a ha n
  refine hfix _ fun σ => ?_
  have := congrArg (PowerSeries.coeff n) (hσ σ a ha)
  rwa [PowerSeries.coeff_map] at this

theorem root_C' {g : ℕ} (G : GaussField₂ p g) {N : ℕ} (hN : 0 < N) {z : G.CC} (hz : z ^ N = 1) : z ∈ G.C' := by
  haveI := G.C'_alg
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero ((N : ℕ) : G.C') := ⟨by exact_mod_cast (Nat.pos_iff_ne_zero.1 hN)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot G.C' N
  have hζ' := hζ.map_of_injective (f := G.C'.subtype) Subtype.val_injective
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hz
  rw [← hi]
  exact pow_mem ζ.2 i

end
end AbsoluteGrothendieck.TransportRankOne.Der
