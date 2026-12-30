import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology InnerProductSpace Real

namespace PolarisationSectionZeros

variable [UptoRestrict] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ}

omit [UptoRestrict] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma eventually_eq_of_mem_discrete [DiscreteTopology Λ] {d : ℂ → W} {z : ℂ}
    (hc : ContinuousAt d z) (hd : ∀ᶠ u in 𝓝 z, d u ∈ Λ) : ∀ᶠ u in 𝓝 z, d u = d z := by
  have hz : d z ∈ Λ := hd.self_of_nhds
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp (isOpen_discrete ({⟨d z, hz⟩} : Set Λ))
  have hmem : d z ∈ O := by
    have : (⟨d z, hz⟩ : Λ) ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
    exact this
  filter_upwards [hd, hc.preimage_mem_nhds (hO.mem_nhds hmem)] with u hu hu'
  have : (⟨d u, hu⟩ : Λ) ∈ Subtype.val ⁻¹' O := hu'
  rw [hOe] at this
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp this)

private lemma analyticOrderAt_hol_add (h : Level Λ n s) {l : W} (hl : l ∈ Λ) {g : ℂ → W} {z : ℂ}
    (hg : AnalyticAt ℂ g z) :
    analyticOrderAt (fun u => hol n s (g u + l)) z = analyticOrderAt (fun u => hol n s (g u)) z := by
  obtain ⟨r, hr, hrl⟩ := h.hol_add hl
  have hfac : AnalyticAt ℂ (fun u => r * exp (π * n * ⟪l, g u⟫_ℂ)) z :=
    analyticAt_const.mul (analyticAt_const.mul (((innerSL ℂ l).analyticAt _).comp hg)).cexp
  have hsec : AnalyticAt ℂ (fun u => hol n s (g u)) z := (h.analytic (g z)).comp hg
  have e : (fun u => hol n s (g u + l)) =
      (fun u => r * exp (π * n * ⟪l, g u⟫_ℂ)) * fun u => hol n s (g u) := by
    funext u; simp [hrl]
  rw [e, analyticOrderAt_mul hfac hsec, hfac.analyticOrderAt_eq_zero.mpr (by simp [hr]), zero_add]

private lemma analyticAt_hol_localLift (h : Level Λ n s) (c : Curve Λ) (e : W) (P : c.C) :
    AnalyticAt ℂ (fun z => hol n s (c.lf P z - e)) (c.pt P) :=
  (h.analytic _).comp ((c.an P).sub analyticAt_const)

private lemma hol_localLift_eq_zero_iff [DiscreteTopology Λ] (h : Level Λ n s) (c : Curve Λ) (e : W)
    (P : c.C) : ∀ᶠ z in 𝓝 (c.pt P),
      (hol n s (c.lf P z - e) = 0 ↔ s (c.x (c.loc P z) - e) = 0) := by
  filter_upwards [c.curve_localLift_near P] with z hz
  obtain ⟨r, hr, hrl⟩ := h.hol_add hz.1
  have : c.lf P z - e = (c.x (c.loc P z) - e) + (c.lf P z - c.x (c.loc P z)) := by abel
  rw [this, hrl]
  simp [hol, hr]

private lemma analyticOrderAt_lift_eq [DiscreteTopology Λ] (h : Level Λ n s) {c : Curve Λ}
    {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} (e : W) (hψ : c.Param ψ U) (hz : z ∈ U) {y : ℂ → W}
    (hy : ∀ᶠ u in 𝓝 z, ContinuousAt y u ∧ y u - c.x (ψ u) ∈ Λ) :
    analyticOrderAt (fun u => hol n s (y u - e)) z =
      analyticOrderAt (fun w => hol n s (c.lf (ψ z) w - e)) (c.pt (ψ z)) := by
  set P := ψ z
  have hPP : c.loc P (c.pt P) = P := (chartAt ℂ P).left_inv (mem_chart_source ℂ P)
  obtain ⟨τ, hτa, hτz, hτd, hτe⟩ :=
    hψ.trans hz (Surf.param_loc P) (mem_chart_target ℂ P) hPP
  have hτz' : τ z = c.pt P := hτz
  have hT : Tendsto τ (𝓝 z) (𝓝 (c.pt P)) := by
    have := hτa.continuousAt.tendsto; rwa [hτz'] at this
  have hlf : AnalyticAt ℂ (c.lf P) (τ z) := by rw [hτz']; exact c.an P
  have hd : ∀ᶠ u in 𝓝 z, y u - c.lf P (τ u) ∈ Λ := by
    filter_upwards [hy, hτe, hT.eventually (c.curve_localLift_near P)] with u hu1 hu2 hu3
    have : y u - c.lf P (τ u) = (y u - c.x (ψ u)) - (c.lf P (τ u) - c.x (c.loc P (τ u))) := by
      rw [hu2]; simp only [Function.comp]; abel
    rw [this]
    exact Λ.sub_mem hu1.2 hu3.1
  have hc : ContinuousAt (fun u => y u - c.lf P (τ u)) z :=
    hy.self_of_nhds.1.sub (hlf.continuousAt.comp hτa.continuousAt)
  have hconst := eventually_eq_of_mem_discrete hc hd
  have hl : y z - c.lf P (τ z) ∈ Λ := hd.self_of_nhds
  have hcongr : (fun u => hol n s (y u - e)) =ᶠ[𝓝 z]
      fun u => hol n s ((c.lf P (τ u) - e) + (y z - c.lf P (τ z))) := by
    filter_upwards [hconst] with u hu
    rw [← hu]; congr 1; abel
  rw [analyticOrderAt_congr hcongr,
    analyticOrderAt_hol_add h hl (g := fun u => c.lf P (τ u) - e)
      ((hlf.comp hτa).sub analyticAt_const), ← hτz']
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => hol n s (c.lf P w - e)) hτa hτd

private lemma exists_zeros_iff [DiscreteTopology Λ] (c : Curve Λ) (h : Level Λ n s) (e : W) :
    (∃ Z, c.Zeros n s e Z) ↔ ∃ P, s (c.x P - e) ≠ 0 := by
  constructor
  · rintro ⟨Z, hZ⟩
    by_contra hall
    simp only [not_exists, not_not] at hall
    obtain ⟨P⟩ := (inferInstance : Nonempty c.C)
    have htop : analyticOrderAt (fun z => hol n s (c.lf P z - e)) (c.pt P) = ⊤ := by
      rw [analyticOrderAt_eq_top]
      filter_upwards [hol_localLift_eq_zero_iff h c e P] with z hz
      exact hz.mpr (hall _)
    rw [hZ P] at htop
    exact ENat.natCast_ne_top _ htop
  · rintro ⟨P₀, hP₀⟩
    set N : Set c.C := {Q | s (c.x Q - e) = 0}
    have hmaps : ∀ P : c.C, map (c.loc P) (𝓝 (c.pt P)) = 𝓝 P ∧
        map (c.loc P) (𝓝[≠] (c.pt P)) = 𝓝[≠] P := by
      intro P
      have hPP : c.loc P (c.pt P) = P := (chartAt ℂ P).left_inv (mem_chart_source ℂ P)
      have h1 := (Surf.param_loc P).map_nhds (mem_chart_target ℂ P)
      have h2 := (Surf.param_loc P).map_nhdsNE (mem_chart_target ℂ P)
      change map (c.loc P) (𝓝 (c.pt P)) = 𝓝 (c.loc P (c.pt P)) at h1
      change map (c.loc P) (𝓝[≠] (c.pt P)) = 𝓝[≠] (c.loc P (c.pt P)) at h2
      rw [hPP] at h1 h2
      exact ⟨h1, h2⟩
    have key : ∀ P, (∀ᶠ Q in 𝓝 P, Q ∈ N) ∨ ∀ᶠ Q in 𝓝[≠] P, Q ∉ N := by
      intro P
      rcases (analyticAt_hol_localLift h c e P).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
      · left
        rw [← (hmaps P).1, eventually_map]
        filter_upwards [h1, hol_localLift_eq_zero_iff h c e P] with z hz hz'
        exact hz'.mp hz
      · right
        rw [← (hmaps P).2, eventually_map]
        filter_upwards [h1, (hol_localLift_eq_zero_iff h c e P).filter_mono nhdsWithin_le_nhds] with z hz hz'
        exact fun h0 => hz (hz'.mpr h0)
    have hiso : ∀ P, ∀ᶠ Q in 𝓝[≠] P, Q ∉ N := by
      set A : Set c.C := {P | ∀ᶠ Q in 𝓝 P, Q ∈ N}
      have hAo : IsOpen A := isOpen_iff_mem_nhds.mpr fun P hP => hP.eventually_nhds
      have hAc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun P hP => by
        rcases key P with h1 | h1
        · exact absurd h1 hP
        filter_upwards [eventually_nhdsWithin_iff.mp h1] with Q hQ hQA
        by_cases hQP : Q = P
        · exact hP (hQP ▸ hQA)
        · exact hQ hQP hQA.self_of_nhds
      rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hAc, hAo⟩ with h0 | h0
      · intro P
        rcases key P with h1 | h1
        · exact absurd (show P ∈ A from h1) (by rw [h0]; exact Set.notMem_empty P)
        · exact h1
      · exact absurd (show P₀ ∈ A by rw [h0]; trivial).self_of_nhds hP₀
    have hne : ∀ P, ∀ᶠ z in 𝓝[≠] (c.pt P), hol n s (c.lf P z - e) ≠ 0 := by
      intro P
      have := hiso P
      rw [← (hmaps P).2, eventually_map] at this
      filter_upwards [this, (hol_localLift_eq_zero_iff h c e P).filter_mono nhdsWithin_le_nhds] with z hz hz'
      exact fun h0 => hz (hz'.mp h0)
    have hfin : ∀ P, analyticOrderAt (fun z => hol n s (c.lf P z - e)) (c.pt P) ≠ ⊤ := by
      intro P htop
      rw [analyticOrderAt_eq_top] at htop
      obtain ⟨z, hz1, hz2⟩ := ((htop.filter_mono nhdsWithin_le_nhds).and (hne P)).exists
      exact hz2 hz1
    have hNc : IsClosed N := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun P hP => by
      filter_upwards [eventually_nhdsWithin_iff.mp (hiso P)] with Q hQ
      by_cases hQP : Q = P
      · exact hQP ▸ hP
      · exact hQ hQP
    have hNd : IsDiscrete N := isDiscrete_iff_nhdsNE.mpr fun P _ => by
      rw [inf_principal_eq_bot]; exact hiso P
    have hNf : N.Finite := hNc.isCompact.finite hNd
    classical
    refine ⟨∑ P ∈ hNf.toFinset,
      Multiset.replicate (analyticOrderAt (fun z => hol n s (c.lf P z - e)) (c.pt P)).toNat P,
      fun P => ?_⟩
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
    split_ifs with hP
    · exact (ENat.natCast_toNat (hfin P)).symm
    · rw [Nat.cast_zero, (analyticAt_hol_localLift h c e P).analyticOrderAt_eq_zero]
      show exp _ * s (c.x P - e) ≠ 0
      exact mul_ne_zero (exp_ne_zero _) hP

end PolarisationSectionZeros

theorem sectionZerosLemmas_holds : SectionZerosLemmasOf := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W _ _ _ Λ _ c n s h e
    exact PolarisationSectionZeros.exists_zeros_iff c h e
  · intro W _ _ _ Λ _ c n s e Z Z' hZ hZ'
    classical
    ext P
    exact_mod_cast (hZ P).symm.trans (hZ' P)
  · intro W _ _ _ Λ _ c n s e Z h hZ P
    classical
    have h1 := (PolarisationSectionZeros.analyticAt_hol_localLift h c e P).analyticOrderAt_ne_zero
    rw [hZ P] at h1
    rw [← Multiset.count_ne_zero]
    simpa [hol, Curve.x] using h1
  · intro W _ _ _ Λ _ c n s e Z h hZ l hl P
    rw [← hZ P]
    have := PolarisationSectionZeros.analyticOrderAt_hol_add h (Λ.neg_mem hl)
      (g := fun z => c.lf P z - e) ((c.an P).sub analyticAt_const)
    convert this using 3 with z
    rw [← sub_eq_add_neg, sub_sub]
  · intro W _ _ _ Λ _ c ψ U z n s e Z h hZ hψ hz y hy
    rw [PolarisationSectionZeros.analyticOrderAt_lift_eq h e hψ hz hy, hZ (ψ z)]

end AbcNumberFields.Torelli
