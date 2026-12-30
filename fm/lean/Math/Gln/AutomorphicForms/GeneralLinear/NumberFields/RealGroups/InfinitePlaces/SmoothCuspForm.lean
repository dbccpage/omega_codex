import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions
open FormsAsCovers.Infinity FormsAsCovers.Infinity.Capelli FormsAsCovers.Infinity.True.ResonantSeries RamanujanBound.Cusp.Spectrum

theorem s_smooth : St_smooth := by
  intro k _ _ n ι ν S α φ₀ hν h0 hne
  obtain ⟨N, hN, μ, φ, φ0, ⟨f1, f2, f3⟩, f4, -⟩ := exists_hasCharacter ι h0 hne
  have lev : IsCuspFormOfLevel N φ := ⟨f1.1, fun κ hκ y => DFunLike.congr_fun (f2 κ hκ) y⟩
  have cj : Continuous fun h : GL (Fin n) ℂ => archGL (ι h) := continuous_archGL.comp ι.continuous
  have key : ∀ b ∈ bumps n, ∃ T ∈ good ι, (∀ u : Fn n k, ⇑(T u) = smoothed ι ν b u) ∧ Grand.Cusp.IsForm S α (T φ) ∧ IsCuspFormOfLevel N (T φ) ∧ Grand.Cusp.Decays (T φ) := by
    intro b hb
    obtain ⟨T, hT, e⟩ := exists_conv ι ν (h := ι) ι.continuous (Weights.continuous_on b) hb
    have e' : ∀ u : Fn n k, ⇑(T u) = smoothed ι ν b u := fun u => funext (e u)
    have g1 : Grand.Cusp.IsForm S α (T φ) := by
      rw [e']
      exact f1.integral ((Weights.continuous_on b).integrable_of_hasCompactSupport hb) cj.measurable (.of_forall fun x _ =>
        Grand.Cusp.mem_unitsOff.2 fun p _ => by rw [comp_archGL]; exact one_mem _)
    refine ⟨T, hT, e', g1, ⟨g1.1, fun κ hκ y => ?_⟩, (Grand.Cusp.decays_iff g1.1.3).2 fun s => hT.2.1 s φ ((Grand.Cusp.decays_iff f1.1.3).1 f3 s)⟩
    rw [e, e]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have c := commute_lift ι hκ (mat x⁻¹)
    rw [True.ResonantSeries.lift, toGL_mat, map_inv, map_inv, inv_inv] at c
    simp only
    rw [mul_assoc, c.eq, ← mul_assoc, lev.2 κ hκ]
  obtain ⟨g₀, hg₀⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact φ0 (BoundedContinuousFunction.ext h)
  have c : Continuous fun x => (conj (φ g₀) * φ (g₀ * archGL (ι x))).re := by fun_prop
  obtain ⟨b, hb, r, r1, r2, r3, r4, r5, r6⟩ := exists_smooth_bump (V := {x | 0 < (conj (φ g₀) * φ (g₀ * archGL (ι x))).re})
    ((isOpen_lt continuous_const c).mem_nhds (by simpa [← normSq_apply] using hg₀))
  obtain ⟨T, hT, e, g1, g2, g3⟩ := key b hb
  refine ⟨N, hN, μ, T φ, φ, fun z => ?_, g1, ⟨g1.1, ⟨N, dvd_rfl, g2.2⟩, g3, fun x => ?_, fun D hD => ?_⟩, g2, fun z => hg₀ (congrFun z g₀), f1, lev, fun D hD ψ hψ => ?_⟩
  · have z := congrFun z g₀
    rw [e, smoothed] at z
    have c' : Continuous fun x => (r x : ℂ) * (conj (φ g₀) * φ (g₀ * archGL (ι x))) := by fun_prop
    have i := c'.integrable_of_hasCompactSupport (μ := ν) ((r3.comp_left (g := ofReal) rfl).mul_right)
    have z' : ∫ x, r x * (conj (φ g₀) * φ (g₀ * archGL (ι x))).re ∂ν = 0 := by
      have := integral_re i
      simp only [RCLike.re_to_complex, re_ofReal_mul] at this
      rw [this]
      simp only [mul_left_comm _ (conj (φ g₀)), integral_const_mul, ← r1]
      rw [z]; simp
    have nn : ∀ x, 0 ≤ r x * (conj (φ g₀) * φ (g₀ * archGL (ι x))).re := fun x => by
      by_cases h : r x = 0
      · simp [h]
      · exact mul_nonneg (r4 x) (r6 h).le
    exact ((r2.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero r3.mul_right nn (mul_ne_zero r5 (r6 r5).ne')).ne' z'
  · obtain ⟨F, hF, -⟩ := takes_smoothed ι ν (one_mem _) hb φ x
    rw [← e] at hF
    refine ⟨F, hF, fun s c => ?_⟩
    obtain ⟨F', h1, h2⟩ := hT.2.2 s c φ ((∏ i, (μ s i - c)) • φ) (fun y => by
      obtain ⟨f, q1, q2⟩ := f4 y
      refine ⟨f, q1, fun g => ?_⟩
      rw [show capAt (leftFunDerivation s) c f = _ from q2 s c, map_smul, q1 g]; rfl) x
    obtain rfl := orbit_unique hF h1
    refine orbit_unique h2 fun g => ?_
    rw [map_smul, map_smul, hF g]; rfl
  · obtain ⟨T', -, e', -, -, g⟩ := key _ (envelope_bumps hD b hb)
    exact ⟨T' φ, by rw [e, e']; exact takes_smoothed ι ν hD hb φ, g⟩
  · refine ⟨fun h => Weights.on h (D b), ⟨Weights.continuous_on _, envelope_bumps hD b hb⟩, fun x => ?_⟩
    obtain ⟨F, h1, h2⟩ := hψ x
    obtain ⟨F', h3, h4⟩ := takes_smoothed ι ν hD hb φ x
    rw [← e] at h3
    obtain rfl := orbit_unique h1 h3
    exact (orbit_one h2).symm.trans (orbit_one h4)

end GeneralLinearForms.Link.A
