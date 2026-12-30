import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators
noncomputable section

theorem setup_smul {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G]
    {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (h : Setup ρ x D) (c : ℂ) (hc : c ≠ 0) :
    Setup ρ (c • x) (D.image (c * ·)) := by
  have hPx : ∀ P : R →ₐ[ℂ] ℂ, P (c • x) = c * P x := fun P => by rw [map_smul, smul_eq_mul]
  have memD : ∀ v : ℂ, c * v ∈ D.image (c * ·) ↔ v ∈ D := fun v => by
    constructor
    · intro hv
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 hv
      rwa [← mul_left_cancel₀ hc hav]
    · intro hv; exact Finset.mem_image_of_mem _ hv
  refine ⟨fun g => ?_, fun f => ?_, fun u hu => ?_, fun P Q hPQ hPD => ?_, fun P hP => ?_, fun f hf => ?_⟩
  · rw [map_smul, h.fix g]
  · obtain ⟨q, hq, hq0⟩ := h.int f
    refine ⟨q.map (compRingHom (C c⁻¹ * X)), hq.map _, ?_⟩
    have hx : aeval (c • x) (C c⁻¹ * X : ℂ[X]) = x := by
      rw [map_mul, aeval_C, aeval_X, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hφ : (aeval (c • x) : ℂ[X] →ₐ[ℂ] R).toRingHom.comp (compRingHom (C c⁻¹ * X)) =
        (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom := by
      refine RingHom.ext fun p => ?_
      change aeval (c • x) (p.comp (C c⁻¹ * X)) = aeval x p
      rw [aeval_comp, hx]
    unfold ev at hq0 ⊢
    rw [eval₂_map, hφ]
    exact hq0
  · have hu' : c⁻¹ * u ∉ D := fun hm => hu (Finset.mem_image.2 ⟨_, hm, mul_inv_cancel_left₀ hc u⟩)
    obtain ⟨P, hP⟩ := h.ex _ hu'
    exact ⟨P, by rw [hPx, hP, mul_inv_cancel_left₀ hc]⟩
  · rw [hPx, hPx] at hPQ
    rw [hPx, memD] at hPD
    exact h.trans P Q (mul_left_cancel₀ hc hPQ) hPD
  · rw [hPx, memD] at hP
    obtain ⟨ε, s, hε, ⟨hs1, hs2⟩, hsP⟩ := h.loc P hP
    have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    have hb : ∀ u ∈ Metric.ball (P (c • x)) (ε * ‖c‖), c⁻¹ * u ∈ Metric.ball (P x) ε := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      rw [hPx] at hu
      have e : c⁻¹ * u - P x = c⁻¹ * (u - c * P x) := by rw [mul_sub, inv_mul_cancel_left₀ hc]
      rw [e, norm_mul, norm_inv]
      calc ‖c‖⁻¹ * ‖u - c * P x‖ < ‖c‖⁻¹ * (ε * ‖c‖) :=
            mul_lt_mul_of_pos_left hu (inv_pos.2 (norm_pos_iff.2 hc))
        _ = ε := by rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    refine ⟨ε * ‖c‖, fun u => s (c⁻¹ * u), mul_pos hε (norm_pos_iff.2 hc), ⟨fun u hu => ?_, fun f => ?_⟩, ?_⟩
    · show s (c⁻¹ * u) (c • x) = u
      rw [map_smul, hs1 _ (hb u hu), smul_eq_mul, mul_inv_cancel_left₀ hc]
    · have hd : DifferentiableOn ℂ (fun u : ℂ => c⁻¹ * u) (Metric.ball (P (c • x)) (ε * ‖c‖)) := by
        fun_prop
      exact (hs2 f).comp hd (fun u hu => hb u hu)
    · show s (c⁻¹ * P (c • x)) = P
      rw [hPx, inv_mul_cancel_left₀ hc, hsP]
  · apply h.red f
    have e : {u : ℂ | ∃ P : R →ₐ[ℂ] ℂ, P (c • x) = u ∧ P f = 0} =
        (c * ·) '' {u : ℂ | ∃ P : R →ₐ[ℂ] ℂ, P x = u ∧ P f = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨P, hP, hf⟩
        exact ⟨P x, ⟨P, rfl, hf⟩, by rw [← hP, hPx]⟩
      · rintro ⟨v, ⟨P, hP, hf⟩, rfl⟩
        exact ⟨P, by rw [hPx, hP], hf⟩
    rw [e] at hf
    exact hf.of_image _

theorem exists_re_inj (D : Finset ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ d ∈ D, ∀ d' ∈ D, (c * d).re = (c * d').re → d = d' := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((D ×ˢ D).image fun p : ℂ × ℂ => (p.1.re - p.2.re) / (p.1.im - p.2.im))
  refine ⟨⟨1, t⟩, fun h => by simpa using congrArg Complex.re h, fun d hd d' hd' he => ?_⟩
  simp only [Complex.mul_re, one_mul] at he
  by_cases hi : d.im = d'.im
  · apply Complex.ext _ hi
    rw [hi] at he
    linarith
  · exfalso
    apply ht
    refine Finset.mem_image.2 ⟨(d, d'), Finset.mem_product.2 ⟨hd, hd'⟩, ?_⟩
    have h0 : d.im - d'.im ≠ 0 := sub_ne_zero.2 hi
    simp only
    rw [div_eq_iff h0]
    linarith

theorem gl_abs : Glue_Cut → Sym_Cut → Ine_Cut → Abs_Cut := by
  intro hG hS hI R _ _ G _ _ ρ x D h
  obtain ⟨c, hc, hre⟩ := exists_re_inj D
  have h' := setup_smul h c hc
  have hPx : ∀ P : R →ₐ[ℂ] ℂ, P (c • x) = c * P x := fun P => by rw [map_smul, smul_eq_mul]
  obtain ⟨g, s, hL, hH⟩ := hG R G ρ (c • x) (D.image (c * ·)) h' (by
    intro e he e' he' hee
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 he'
    rw [hre d hd d' hd' hee])
  have htop := hS R G ρ (c • x) _ h' _ s hH
  refine ⟨fun d => g (c * d), fun d hd => ?_, ?_⟩
  · obtain ⟨P, hP, hR⟩ := hI R G ρ (c • x) (c * d) (g (c * d)) h'.int
      (hL _ (Finset.mem_image_of_mem _ hd))
    exact ⟨P, mul_left_cancel₀ hc (by rw [← hPx, hP]), hR⟩
  · rw [← htop, Finset.coe_image, Set.image_image]

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
