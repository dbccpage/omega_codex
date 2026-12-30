import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaOnRoots

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem decomposition_surjective_at_rational_point : Dec_Cut := by
  intro K _ _ Ω _ _ _ _ _ O b τ hO
  have hfix : ∀ f : RatFunc K, τ (algebraMap (RatFunc K) Ω f) = algebraMap (RatFunc K) Ω f := τ.commutes
  have hKO : ∀ c : K, τ (algebraMap K Ω c) = algebraMap K Ω c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω, hfix]
  let O' : ValuationSubring Ω := O.comap (τ : Ω →+* Ω)
  have hO' : ∀ z, z ∈ O' ↔ τ z ∈ O := fun z ↦ Iff.rfl
  have hx0 : algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω b ≠ 0 := by
    rw [sub_ne_zero]; intro h
    refine transcendental_lineCoordinate K Ω ?_
    show IsAlgebraic K (algebraMap (RatFunc K) Ω RatFunc.X)
    rw [h]; exact isAlgebraic_algebraMap b
  have hxf : τ (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω b) =
      algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω b := by rw [map_sub, hfix, hKO]
  have hAt : IsPlaceOverPoint K O' (algebraMap K Ω b) := by
    refine ⟨hO.1, fun c ↦ by rw [hO', hKO]; exact hO.2.1 c, ?_⟩
    have h2 := hO.2.2
    rw [ValuationSubring.mem_nonunits_iff, valuation_lt_one_iff_inv_not_mem₃ O hx0] at h2
    rw [ValuationSubring.mem_nonunits_iff, valuation_lt_one_iff_inv_not_mem₃ O' hx0, hO', map_inv₀, hxf]
    exact h2
  obtain ⟨a1, ha1, hne1, hp1, -⟩ := ge_at hO
  obtain ⟨a2, ha2, hne2, hp2, -⟩ := ge_at hAt
  have h12 : a1 = a2 := (algebraMap (AA K Ω) Ω).injective (ha1.trans ha2.symm)
  subst h12
  have heq := congrArg Subtype.val (place_eq_of_ord_xm_pos hp1 hp2)
  have := ge_gal (K := K) (Ω := Ω)
  obtain ⟨g, hg⟩ := valuationSubring_conj_of_isGalois (L := RatFunc (AA K Ω)) O O' fun x ↦ by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap]
    exact Iff.of_eq (congrArg (x ∈ ·) heq)
  refine ⟨τ * iota K Ω g, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [AlgEquiv.mul_apply, ge_iota_apply, ← hO', ← hg]
  · rw [AlgEquiv.mul_apply, ge_iota_geo g z hz]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
