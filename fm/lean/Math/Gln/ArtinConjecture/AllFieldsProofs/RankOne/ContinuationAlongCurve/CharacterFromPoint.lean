import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinSoluble ArtinSoluble.L Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
  [NormedField C] {ι : Λ →+* C}

theorem exists_chars (hι : IsPoint ι) (hp : (p : Λ) ∈ maximalIdeal Λ) (δ : G →* Λˣ) (hh : ∀ g, (δ g : Λ) - 1 ∈ maximalIdeal Λ) :
    ∃ χ₀ : Chars G C, ∀ g, (χ₀ g : C) = ι (δ g) := by
  obtain ⟨M, ρ, h0, h1, h⟩ := hι
  refine ⟨⟨(Units.map ι.toMonoidHom).comp δ, ?_⟩, fun _ => rfl⟩
  refine Units.isEmbedding_val₀.continuous_iff.2 (Metric.continuous_iff'.2 fun g ε hε => ?_)
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem hp hh n
  filter_upwards [(U.isOpen.preimage (continuous_const_mul g⁻¹)).mem_nhds (show g⁻¹ * g ∈ U by simp [one_mem])] with x hx
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm]
  change ‖ι (δ x : Λ) - ι (δ g : Λ)‖ ≤ _
  rw [← map_sub]
  refine h n _ ?_
  rw [show (δ x : Λ) = δ g * δ (g⁻¹ * x) by rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left], ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ (hU _ hx)

theorem point_int [NormedAlgebra ℂ_[p] C] (hι : IsPoint ι) (hp : (p : Λ) ∈ maximalIdeal Λ) (f : ℤ_[p] →+* Λ) (z : ℤ_[p]) :
    ι (f z) = algebraMap ℂ_[p] C (algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])) := by
  let g : ℤ_[p] →+* C := (algebraMap ℂ_[p] C).comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
  change ι (f z) = g z
  obtain ⟨M, ρ, h0, h1, h⟩ := hι
  have key : ∀ n : ℕ, ‖ι (f z) - g z‖ ≤ M * ρ ^ n + (p : ℝ)⁻¹ ^ n := fun n => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n z)
    rw [sub_eq_iff_eq_add'.1 hw, map_add, map_add, map_add, map_natCast, map_natCast, map_natCast, add_sub_add_left_eq_sub]
    refine (norm_sub_le _ _).trans (add_le_add (h n _ ?_) ?_)
    · rw [map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)
    · simp only [g, RingHom.comp_apply, norm_algebraMap']
      change ‖(((p : ℤ_[p]) ^ n * w : ℤ_[p]) : ℚ_[p])‖ ≤ _
      rw [← PadicInt.norm_def, norm_mul, norm_pow, PadicInt.norm_p]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one w)
  have q : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (x := atTop) ?_ key))
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q)

end ArtinAllFieldsProofs.RankOneLaplace
