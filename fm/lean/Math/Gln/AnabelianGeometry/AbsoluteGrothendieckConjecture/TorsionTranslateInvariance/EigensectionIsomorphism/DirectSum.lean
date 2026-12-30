import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.DirectSumRadius

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem dir_main : DirectSumReduction p := by
  intro hF hG CC _ _ _ _ _ io h h' k β β0 c hio hL hL0 hc hcb hrng
  obtain ⟨-, hPsi, hInd, hConv, -⟩ := hF CC io h β hio hL
  obtain ⟨hyp180, -⟩ := hF CC io h' β0 hio hL0
  obtain ⟨hGen, -⟩ := hG CC io h β hio hL
  have hφ' : ∀ a', ∃ a, Cong k a 0 ∧ β0 a' = β a := fun a' => (hrng (β0 a')).1 ⟨a', rfl⟩
  choose φ hφ0 hφ using hφ'
  have hgood : ∀ r1 : ℝ, ∃ r, r1 ≤ r ∧ 0 < r ∧ (∃ a : CC, ‖a‖ = r) ∧ ∃ (n : ℕ) (ζ : Fin n → Fin h → ℤ_[p]),
      Sys β r ζ ∧ ∀ a, r * ‖β a‖ < expConvergenceRadius p → Cong k a 0 := by
    intro r1
    obtain ⟨r, hr1, hr, hra, n, ζ, hS⟩ := hGen (max r1 (expConvergenceRadius p / (c * (p : ℝ) ^ (-(k : ℤ)))))
    refine ⟨r, (le_max_left _ _).trans hr1, hr, hra, n, ζ, hS, cong_zero_of_norm_lt_expConvergenceRadius hc hcb hr ?_⟩
    have hpk : 0 < c * (p : ℝ) ^ (-(k : ℤ)) :=
      mul_pos hc (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    have h2 := (le_max_right _ _).trans hr1
    rw [div_le_iff₀ hpk] at h2
    linarith
  have hHol : ∀ f, Hol β0 f → Hol β f := by
    intro f hf r hr
    obtain ⟨T, g, hR⟩ := hf r hr
    obtain ⟨T', g', hR', -⟩ := exists_rep_reindex_constantCoeff hr.le hR φ hφ
    exact ⟨T', g', hR'⟩
  refine ⟨fun f hf => ⟨hHol f hf, fun ψ hψ => ?_⟩, fun ι _ ξ hξ => ⟨fun g hg hs => ?_, fun hcov f hf => ?_⟩⟩
  · have hT : Tors β ψ := by
      refine ⟨⟨k, hψ⟩, fun a ha => ?_⟩
      have h1 := hcb a
      rw [ha, norm_zero] at h1
      have h2 : ‖a‖ ≤ 0 := by nlinarith [norm_nonneg a]
      rw [norm_le_zero_iff.1 h2, AddChar.map_zero_eq_one]
    obtain ⟨r0, hr0⟩ := (hPsi ψ hT).2.1 f (hHol f hf)
    have hpos : (0 : ℝ) < max r0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨T, g, hR⟩ := hf _ hpos
    obtain ⟨T', g', hR', -, hF'⟩ := exists_rep_reindex_constantCoeff hpos.le hR φ hφ
    rw [hr0 _ (le_max_left _ _) T' g' hR', hF' ψ, hR.1, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [addChar_eq_one_of_cong_zero ψ hψ (hφ0 a), one_mul, map_mul, linearBounds_constantCoeff_es, one_mul]
  · obtain ⟨r, -, hr, hra, n, ζ, hS, hlg⟩ := hgood 1
    exact exp_expansion_unique_of_holR hL hr (fun y => hConv r y hr) (fun n y g => hInd r n y g hr hra) hS hlg φ hφ hφ0 ξ hξ
      g 0 (fun i => hg i r hr) (fun _ => ⟨∅, fun _ => 0, by simp, by simp⟩) (by rw [hs]; simp)
  · have hdec : ∀ r, 0 < r → ∃ g : ι → PowerSeries CC, (∀ i, IsHolomorphicOverRadius β0 r (g i)) ∧
        f = ∑ i, es (β (ξ i)) * g i := by
      intro r hr
      classical
      obtain ⟨T, G, hR⟩ := hf r hr
      choose cl hcl using hcov
      have hχ : ∀ a, ∃ a', β (a - ξ (cl a)) = β0 a' := fun a =>
        (hrng _).2 ⟨_, fun m => by simpa using hcl a m, rfl⟩
      choose χ hχ using hχ
      refine ⟨fun i => ∑ a ∈ T with cl a = i, es (β0 (χ a)) * G a, fun i => ?_, ?_⟩
      · exact holR_sum (fun f g hf hg => (hyp180 r hr f g hf hg).1) _ _
          fun a ha => holR_es_mul_of_conv _ (hR.2 a (Finset.mem_filter.1 ha).1)
      · rw [hR.1, ← Finset.sum_fiberwise T cl]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨-, hai⟩ := Finset.mem_filter.1 ha
        rw [← mul_assoc, ← expSeries_add₅, ← hχ a, hai, ← lin_map_add₂ hL, show ξ i + (a - ξ i) = a by abel]
    obtain ⟨r0, -, hr0, hra0, n, ζ, hS, hlg⟩ := hgood 1
    obtain ⟨g, hg, hfg⟩ := hdec r0 hr0
    refine ⟨g, fun i r hr => ?_, hfg⟩
    obtain ⟨r', hr', hr'0, -, -⟩ := hgood (max r r0)
    obtain ⟨g', hg', hfg'⟩ := hdec r' hr'0
    have mono : ∀ {q : PowerSeries CC} {s : ℝ}, 0 < s → s ≤ r' → IsHolomorphicOverRadius β0 r' q → IsHolomorphicOverRadius β0 s q :=
      fun hs hsr hq => (hyp180 r' hr'0 _ _ hq hq).2.2.2 _ hs hsr
    have heq : g = g' := exp_expansion_unique_of_holR hL hr0 (fun y => hConv r0 y hr0) (fun n y g => hInd r0 n y g hr0 hra0) hS hlg
      φ hφ hφ0 ξ hξ g g' hg (fun i => mono hr0 ((le_max_right _ _).trans hr') (hg' i)) (hfg.symm.trans hfg')
    rw [heq]
    exact mono hr ((le_max_left _ _).trans hr') (hg' i)

end
end AbsoluteGrothendieck.W72.Iso
