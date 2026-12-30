import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.MultiplicativeSplitting
open NormedSpace Filter Topology

theorem exists_eq_exp_mul_exp_of_near_one {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedRing Z] [NormedAlgebra ℂ Z] [CompleteSpace Z] (a : X →L[ℂ] Z) (b : Y →L[ℂ] Z)
    (hs : ∀ z : Z, ∃ (x : X) (y : Y), z = a x + b y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Z, ‖z - 1‖ < δ → ∃ (x : X) (y : Y), z = exp (a x) * exp (b y) := by
  have key : ∀ L : X × Y →L[ℂ] Z, HasStrictFDerivAt (fun p : X × Y => exp (L p)) L 0 := by
    intro L
    have h0 : HasStrictFDerivAt (exp : Z → Z) (1 : Z →L[ℂ] Z) (L 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    exact h0.comp 0 L.hasStrictFDerivAt
  have h1 := key (a.comp (ContinuousLinearMap.fst ℂ X Y))
  have h2 := key (b.comp (ContinuousLinearMap.snd ℂ X Y))
  have h3 := (h1.mul' h2).map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    intro z
    obtain ⟨x, y, h⟩ := hs z
    refine ⟨(x, y), ?_⟩
    simp [h, add_comm])
  have h4 := Filter.range_mem_map (f := 𝓝 (0 : X × Y))
    (m := (fun p : X × Y => exp ((a.comp (ContinuousLinearMap.fst ℂ X Y)) p)) *
      fun p : X × Y => exp ((b.comp (ContinuousLinearMap.snd ℂ X Y)) p))
  rw [h3] at h4
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp h4
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨p, hp⟩ := hb (a := z) (by simpa [dist_eq_norm] using hz)
  exact ⟨p.1, p.2, by simpa using hp.symm⟩

theorem ringHom_map_banachExp_of_continuous {A B : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] (f : A →+* B) (hf : Continuous f) (x : A) :
    f (exp x) = exp (f x) :=
  map_exp_of_mem_ball (𝕂 := ℂ) f hf x ((expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

end AbsoluteGrothendieck.BanachHolomorphicSplitting.MultiplicativeSplitting
