import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.AlmostInvariantFractions

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ax_main (hN : IsNormProperties p) (_ : IndependenceStatement p) (hP : FractionFieldNormCompletion) : AxDescentStatement p := ax_of hN hP

theorem radiusScaling_add {m : ℕ} (a b : ℕ) (r : Fin (m + 1) → ℝ) : pr p (a + b : ℕ) r = pr p b (pr p a r) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext i
  simp only [pr, Nat.cast_add, zpow_add₀ hp0]
  ring

theorem almostInvariantFromLowLevel_of_bound (hN : IsNormProperties p) (hD : WeightZeroOneDecomposition p) (hR : AlmostInvariantLowLevelBound p) (hP : FractionFieldNormCompletion) : AlmostInvariantFromLowLevel p := by
  intro hp3 g m G B Y H hH ε hε0 hε1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := one_pos.trans hp1
  obtain ⟨CF, hCF, hDec⟩ := hD g m G B Y H hH
  obtain ⟨cR, hcR, hRR⟩ := hR hp3 g m G B Y H CF hH
  obtain ⟨M, hM, hM'⟩ : ∃ M : ℝ, 0 < M ∧ cR * (CF * ((p : ℝ) ^ 2 * M)) = ((p : ℝ) ^ 2)⁻¹ :=
    ⟨((p : ℝ) ^ 4 * cR * CF)⁻¹, by positivity, by field_simp⟩
  obtain ⟨e, he⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.frobeniusPowerBinomialBound_thm p Fact.out ε hε0.le hε1 (-Real.logb p M)
  rw [neg_neg, Real.rpow_logb hp0 hp1.ne' hM] at he
  refine ⟨e, fun r hr => ?_⟩
  obtain ⟨m', hm'⟩ := hDec r hr
  have hr0 := hr m'
  obtain ⟨ν1, hν1⟩ : ∃ ν1 : ℕ, ∀ ν0, IsMultiplicativeSpectralNorm B.β (pr p m' r) ν0 → ∀ (k j : ℕ) (a : Fin B.h → ℤ_[p]), j + ν1 ≤ k →
      a ∉ pA p B.h (j + 1) → ∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, v ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, ∀ t, B.ac Y σ a - a = (p : ℤ_[p]) ^ k • t →
        ν0 (axT B Y σ u * br B.β t * v - u * axT B Y σ v) ≤ ε * ν0 v ^ 2) → ν0 u ≤ cR * ε * ν0 v := by
    by_cases h : ∃ ν0, IsMultiplicativeSpectralNorm B.β (pr p m' r) ν0
    · obtain ⟨ν0, h0⟩ := h
      obtain ⟨ν1, h1⟩ := hRR _ ν0 hr0 h0 (hm' 0 ν0 h0).1
      refine ⟨ν1, fun ν' h' k j a hk ha u hu v hv hv0 ε' hε' => ?_⟩
      have hq := (hN G.CC G.io m B.h B.β _ ν0 (ax_Lin B) hr0 h0).1 ν' h'
      have huR := mem_exponentialSumSubring_of_mem_groupRing B hr0 hu
      have hvR := mem_exponentialSumSubring_of_mem_groupRing B hr0 hv
      rw [hq u huR, hq v hvR]
      refine h1 k j a hk ha u hu v hv hv0 ε' fun σ hσ t ht => ?_
      have := hε' σ hσ t ht
      rwa [hq v hvR, hq _ (sub_mem (mul_mem (mul_mem (ax_T_iso B Y hN hr0 h0 σ huR).1
        (mem_exponentialSumSubring_of_mem_groupRing B hr0 (leafCharacter_mem_groupRing B (F := Set.univ) (Set.mem_univ t)))) hvR)
        (mul_mem huR (ax_T_iso B Y hN hr0 h0 σ hvR).1))] at this
    · exact ⟨0, fun ν0 h0 => (h ⟨ν0, h0⟩).elim⟩
  refine ⟨m' + ν1, fun t t' ν κ htt hν hκ x hx y hy hy0 hxy hmv => ?_⟩
  rw [add_assoc] at hν hx hy
  have hr1 := hr (m' + (ν1 + t') : ℕ)
  have hI := hN G.CC G.io m B.h B.β _ ν (ax_Lin B) hr1 hν
  have hν0 := hI.2.2.2.2.2.1 (ν1 + t') _ (radiusScaling_add _ _ r) hr0
  obtain ⟨X⟩ := nonempty_completedFractionField B Y hN hP hr1 hν
  replace hx : x ∈ exponentialSumSubring B hr1 := hx
  replace hy : y ∈ exponentialSumSubring B hr1 := hy
  have hy1 : 0 < ν y := X.J_norm hy ▸ norm_pos_iff.2 (X.J_ne hy hy0)
  have hκ1 : 0 < ‖κ‖ ^ p ^ e := pow_pos (norm_pos_iff.2 hκ) _
  set z := X.J x / X.J y with hz
  have hz1 : ‖z‖ ≤ ‖κ‖ := by rwa [hz, norm_div, X.J_norm hx, X.J_norm hy, div_le_iff₀ hy1]
  have hz2 : ∀ σ ∈ H, ‖X.ψ σ z - z‖ ≤ ε * ‖κ‖ := fun σ hσ => by
    have := hmv σ hσ
    rw [ax_act, ax_act, X.move σ hx hy hy0] at this
    exact le_of_mul_le_mul_right this (by positivity)
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hκ1 hp1
  set c : G.CC := (p : G.CC) ^ (-(n + 1)) with hc
  have hcn : ‖c‖ = (p : ℝ) ^ (n + 1) := by rw [hc, norm_zpow, G.norm_p, inv_zpow', neg_neg]
  have hc0 : 0 < ‖c‖ := by rw [hcn]; positivity
  have hψc : ∀ σ, X.ψ σ (X.κ c) = X.κ c := fun σ => by simp only [hc, map_zpow₀, map_natCast]
  set g1 := z ^ p ^ e / X.κ c with hg1
  have hg : ∀ σ ∈ H, ‖X.ψ σ g1 - g1‖ ≤ M := fun σ hσ => by
    rw [hg1, map_div₀, hψc, map_pow, ← sub_div, norm_div, X.κ_norm, div_le_iff₀ hc0]
    refine (ax_frob X.norm_p hε0.le hM.le he hz1 (hz2 σ hσ)).trans ?_
    rw [hcn]
    gcongr
  have hpM : M ≤ (p : ℝ) ^ 2 * M := le_mul_of_one_le_left hM.le (one_le_pow₀ hp1.le)
  obtain ⟨u, hu, v, hv, hv0, h1⟩ := X.ax H g1 M hM fun σ h _ => hg σ h
  rw [max_eq_left hpM] at h1
  obtain ⟨u0, hu0, v0, hv0', hv00, h2⟩ := X.low (H := H) (k := ν1 + t') (t := t) (CF := CF) (cR := cR)
    (δ := (p : ℝ) ^ 2 * M) (by omega) (by positivity) (by positivity) (by positivity) hI.2.2.1
    (hm' _ ν hν).2 (fun a ha => by
      rcases t with _ | j
      · exact (ha fun l => by simp).elim
      · intro U hU V hV hV0 ε' hε'
        exact hν1 _ hν0 (ν1 + t') j a (by omega) ha U hU V hV hV0 ε' hε') hu hv hv0 (fun σ hσ => by
      have e' : X.ψ σ (X.J u / X.J v) - X.J u / X.J v =
          (X.ψ σ g1 - g1) + ((g1 - X.J u / X.J v) + -X.ψ σ (g1 - X.J u / X.J v)) := by rw [map_sub]; ring
      rw [e']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hg σ hσ).trans hpM) ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
      rwa [norm_neg, X.ψ_norm])
  have h3 : ‖g1 - X.J u0 / X.J v0‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    rw [← sub_add_sub_cancel g1 (X.J u / X.J v), ← hM']
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans ?_) h2)
    exact (le_mul_of_one_le_left (by positivity) hCF).trans (le_mul_of_one_le_left (by positivity) hcR)
  have hU : C (c / κ ^ p ^ e) * u0 ∈ GroupRingImage₂ B.β Set.univ (pA p B.h t) :=
    mul_mem (ax_C_mem B (Set.mem_univ _)) (groupRing_mono B (Set.subset_univ _) subset_rfl hu0)
  obtain ⟨x0, hx0, ex0⟩ := ax_S_surj B _ t hU
  obtain ⟨y0, hy0', ey0⟩ := ax_S_surj B _ t (groupRing_mono B (Set.subset_univ _) subset_rfl hv0')
  refine ⟨x0, hx0, y0, hy0', fun h => hv00 (by rw [← ey0, h, map_zero]), ?_⟩
  have hu0R := mem_exponentialSumSubring_of_mem_groupRing B hr1 hu0
  have hv0R := mem_exponentialSumSubring_of_mem_groupRing B hr1 hv0'
  have hcR' := ax_C_R B hr1 c
  have hv1 : 0 ≤ ν v0 := X.J_norm hv0R ▸ norm_nonneg _
  have e2 : C (κ ^ p ^ e) * y ^ p ^ e * (C (c / κ ^ p ^ e) * u0) = (y ^ p ^ e * C c) * u0 := by
    rw [← mul_div_cancel₀ c (pow_ne_zero (p ^ e) hκ), map_mul, mul_div_cancel₀ c (pow_ne_zero (p ^ e) hκ)]
    ring
  have hC0 : (C c : PS m G.CC) ≠ 0 := fun h => by
    rw [← X.κ_norm, ← X.J_C, h, X.J_zero, norm_zero] at hc0
    exact lt_irrefl _ hc0
  rw [ax_sc, ax_sc, ex0, ey0, e2, X.frac (pow_mem hx _) (mul_mem (pow_mem hy _) hcR') hu0R hv0R
    (mul_ne_zero (pow_ne_zero _ hy0) hC0) hv00, X.J_mul (pow_mem hy _) hcR', X.J_pow hx, X.J_pow hy, X.J_C,
    ← div_div, ← div_pow, ← X.J_norm (mul_mem (pow_mem hy _) hcR'), X.J_mul (pow_mem hy _) hcR', X.J_pow hy,
    X.J_C, norm_mul, norm_pow, X.J_norm hy, X.κ_norm, hcn, zpow_add_one₀ hp0.ne', mul_pow]
  calc _ ≤ ((p : ℝ) ^ 2)⁻¹ * (ν y ^ p ^ e * (‖κ‖ ^ p ^ e * p)) * ν v0 := by gcongr
    _ = _ := by field_simp

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
