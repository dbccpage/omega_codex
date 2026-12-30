import Mathlib
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.AbstractStatements
section
open Filter Topology
noncomputable section
namespace IsobaricSumTheory.Qb
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem analyticAt_det₂ [FiniteDimensional ℂ W] {A : ℂ → W →L[ℂ] W} {t₀ : ℂ} (hA : AnalyticAt ℂ A t₀) :
    AnalyticAt ℂ (fun t => (A t).det) t₀ := by
  classical
  let b := Module.finBasis ℂ W
  have h : (fun t => (A t).det) = fun t => ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ W)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, b.coord (σ i) (A t (b i)) := by
    funext t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp [LinearMap.toMatrix_apply]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have h1 : AnalyticAt ℂ (fun t => A t (b i)) t₀ :=
    ((ContinuousLinearMap.apply ℂ W (b i)).analyticAt _).comp hA
  exact ((LinearMap.toContinuousLinearMap (b.coord (σ i))).analyticAt _).comp h1

theorem analyticAt_clm_comp {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : ℂ → Y →L[ℂ] Z} {g : ℂ → X →L[ℂ] Y} {t₀ : ℂ}
    (hf : AnalyticAt ℂ f t₀) (hg : AnalyticAt ℂ g t₀) : AnalyticAt ℂ (fun t => f t ∘L g t) t₀ :=
  ((ContinuousLinearMap.compL ℂ X Y Z).analyticAt_bilinear _).comp₂ hf hg

theorem analyticAt_clm_apply₂ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : ℂ → X →L[ℂ] Y} {g : ℂ → X} {t₀ : ℂ}
    (hf : AnalyticAt ℂ f t₀) (hg : AnalyticAt ℂ g t₀) : AnalyticAt ℂ (fun t => f t (g t)) t₀ :=
  ((ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).analyticAt_bilinear _).comp₂ hf hg

theorem bij_of_det [FiniteDimensional ℂ W] {A : W →L[ℂ] W} (h : A.det ≠ 0) : Function.Bijective A := by
  have : IsUnit (A : W →ₗ[ℂ] W) := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact (Module.End.isUnit_iff _).1 this

theorem inj_of_det [FiniteDimensional ℂ W] {l : E →L[ℂ] W} {ψ : W →L[ℂ] E} (h : (l ∘L ψ).det ≠ 0) :
    Function.Injective ψ :=
  Function.Injective.of_comp (f := l) (bij_of_det h).1

theorem det_rank_one [FiniteDimensional ℂ W] (φ : W →L[ℂ] ℂ) (w : W) (h : φ w = 1) (c : ℂ) :
    ((1 - φ.smulRight w) + c • φ.smulRight w).det = c := by
  have : (((1 - φ.smulRight w) + c • φ.smulRight w : W →L[ℂ] W) : W →ₗ[ℂ] W)
      = LinearMap.transvection (φ : W →ₗ[ℂ] ℂ) ((c - 1) • w) := by
    ext x
    simp [LinearMap.transvection.apply, smul_smul, sub_smul, mul_comm, smul_sub]
    abel
  rw [ContinuousLinearMap.det, this, LinearMap.transvection.det]
  simp [h]

theorem saturate [CompleteSpace E] [FiniteDimensional ℂ W] (l : E →L[ℂ] W) (t₀ : ℂ) (u : ℂ → ℂ)
    (hu : ContinuousAt u t₀) (hu0 : u t₀ ≠ 0) (n : ℕ) : ∀ (f : ℂ → W →L[ℂ] E), AnalyticAt ℂ f t₀ →
    (∀ᶠ t in 𝓝[≠] t₀, (l ∘L f t).det = (t - t₀) ^ n * u t) →
    ∃ (ψ : ℂ → W →L[ℂ] E) (B : ℂ → W →L[ℂ] W), ContinuousAt ψ t₀ ∧ Function.Injective (ψ t₀) ∧
      ∀ᶠ t in 𝓝[≠] t₀, Function.Bijective (B t) ∧ ψ t ∘L B t = f t := by
  have triv : ∀ (f : ℂ → W →L[ℂ] E), AnalyticAt ℂ f t₀ → Function.Injective (f t₀) →
      ∃ (ψ : ℂ → W →L[ℂ] E) (B : ℂ → W →L[ℂ] W), ContinuousAt ψ t₀ ∧ Function.Injective (ψ t₀) ∧
      ∀ᶠ t in 𝓝[≠] t₀, Function.Bijective (B t) ∧ ψ t ∘L B t = f t := fun f hf hi =>
    ⟨f, fun _ => ContinuousLinearMap.id ℂ W, hf.continuousAt, hi,
      Eventually.of_forall fun t => ⟨Function.bijective_id, rfl⟩⟩
  induction n with
  | zero =>
    intro f hf hd
    refine triv f hf (inj_of_det (l := l) ?_)
    have h1 : ContinuousAt (fun t => (l ∘L f t).det) t₀ := (analyticAt_det₂ (analyticAt_clm_comp analyticAt_const hf)).continuousAt
    have h2 : (l ∘L f t₀).det = u t₀ :=
      tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] t₀) (h1.tendsto.mono_left nhdsWithin_le_nhds)
        (hu.tendsto.mono_left nhdsWithin_le_nhds) (hd.mono fun t ht => by simpa using ht)
    rwa [h2]
  | succ n ih =>
    intro f hf hd
    by_cases hi : Function.Injective (f t₀)
    · exact triv f hf hi
    obtain ⟨w, hw, hw0⟩ : ∃ w, f t₀ w = 0 ∧ w ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hi ((injective_iff_map_eq_zero (f t₀)).2 hc)
    obtain ⟨φ, hφ⟩ : ∃ φ : W →L[ℂ] ℂ, φ w = 1 := SeparatingDual.exists_eq_one hw0
    have hds : AnalyticAt ℂ (dslope f t₀) t₀ := by
      obtain ⟨p, hp⟩ := hf
      exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
    let P : W →L[ℂ] W := φ.smulRight w
    let g : ℂ → W →L[ℂ] E := fun t => f t ∘L (1 - P) + dslope f t₀ t ∘L P
    let B₁ : ℂ → W →L[ℂ] W := fun t => (1 - P) + (t - t₀) • P
    have hg : AnalyticAt ℂ g t₀ := (analyticAt_clm_comp hf analyticAt_const).add (analyticAt_clm_comp hds analyticAt_const)
    have hB : ∀ t, (B₁ t).det = t - t₀ := fun t => det_rank_one φ w hφ _
    have hgB : ∀ t, g t ∘L B₁ t = f t := by
      intro t
      have h1 : (t - t₀) • dslope f t₀ t w = f t w := by
        have : ((t - t₀) • dslope f t₀ t) w = (f t - f t₀) w := by rw [sub_smul_dslope]
        rwa [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, hw, sub_zero] at this
      ext x
      simp [g, B₁, P, hφ, smul_smul, mul_comm (t - t₀)]
      rw [mul_smul, h1]
      simp
    obtain ⟨ψ, B, h1, h2, h3⟩ := ih g hg (by
      filter_upwards [hd, self_mem_nhdsWithin] with t ht htn
      have hne : t - t₀ ≠ 0 := sub_ne_zero.2 htn
      rw [← hgB t, ← ContinuousLinearMap.comp_assoc] at ht
      have : ((l ∘L g t) ∘L B₁ t).det = (l ∘L g t).det * (B₁ t).det := by
        exact LinearMap.det_comp ((l ∘L g t : W →L[ℂ] W) : W →ₗ[ℂ] W) (B₁ t : W →ₗ[ℂ] W)
      rw [this, hB] at ht
      apply mul_right_cancel₀ hne
      rw [ht]; ring)
    refine ⟨ψ, fun t => B t ∘L B₁ t, h1, h2, ?_⟩
    filter_upwards [h3, self_mem_nhdsWithin] with t ht htn
    refine ⟨ht.1.comp (bij_of_det (by rw [hB]; exact sub_ne_zero.2 htn)), ?_⟩
    rw [← ContinuousLinearMap.comp_assoc, ht.2, hgB]

theorem generic_ne {D : Set ℂ} (hD : IsPreconnected D) {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a D) {s : ℂ}
    (hs : s ∈ D) (h : a s ≠ 0) : ∀ x ∈ D, ∀ᶠ t in 𝓝[≠] x, a t ≠ 0 := fun x hx =>
  (ha x hx).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
    h (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD hx h0 hs)

theorem cramer {ι κ : Type} {D : Set ℂ} (hD : IsPreconnected D) (μ : ι → ℂ → E →L[ℂ] ℂ)
    (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) D) (x : ℂ) (hx : x ∈ D) (s : Finset κ) : ∀ (g : κ → ℂ → E),
    (∀ j, AnalyticOnNhd ℂ (g j) D) →
    (∀ᶠ t in 𝓝[≠] x, ∀ ψ, (∀ i, μ i t ψ = 0) → ∃ c : κ → ℂ, ψ = ∑ j ∈ s, c j • g j t) →
    ∀ᶠ t in 𝓝[≠] x, ∀ ψ, (∀ i, μ i t ψ = 0) →
      ∃ f : ℂ → E, AnalyticOnNhd ℂ f D ∧ f t = ψ ∧ ∀ z ∈ D, ∀ i, μ i z (f z) = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hs
    by_cases h0 : ∀ j ∈ s, ∀ z ∈ D, ∀ i, μ i z (g j z) = 0
    · filter_upwards [hs] with t ht ψ hψ
      obtain ⟨c, hc⟩ := ht ψ hψ
      refine ⟨fun z => ∑ j ∈ s, c j • g j z, fun z hz => ?_, hc.symm, fun z hz i => ?_⟩
      · exact Finset.analyticAt_fun_sum _ fun j _ => (hg j z hz).const_smul
      · rw [map_sum]
        exact Finset.sum_eq_zero fun j hj => by rw [map_smul, h0 j hj z hz i, smul_zero]
    push Not at h0
    obtain ⟨j₀, hj₀, z₀, hz₀, i₀, hne⟩ := h0
    have hm : ∀ j, AnalyticOnNhd ℂ (fun z => μ i₀ z (g j z)) D := fun j z hz => analyticAt_clm_apply₂ (hμ i₀ z hz) (hg j z hz)
    refine ih (s.erase j₀) (Finset.erase_ssubset hj₀)
      (fun j z => μ i₀ z (g j₀ z) • g j z - μ i₀ z (g j z) • g j₀ z)
      (fun j z hz => ((hm j₀ z hz).smul (hg j z hz)).sub ((hm j z hz).smul (hg j₀ z hz))) ?_
    filter_upwards [hs, generic_ne hD (hm j₀) hz₀ hne x hx] with t ht ha ψ hψ
    obtain ⟨c, hc⟩ := ht ψ hψ
    refine ⟨fun j => c j / μ i₀ t (g j₀ t), ?_⟩
    have h1 := hψ i₀
    rw [hc, map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    rw [Finset.sum_erase _ (by simp)]
    have h2 : ∀ j, (c j / μ i₀ t (g j₀ t)) • (μ i₀ t (g j₀ t) • g j t - μ i₀ t (g j t) • g j₀ t)
        = c j • g j t - ((μ i₀ t (g j₀ t))⁻¹ * (c j * μ i₀ t (g j t))) • g j₀ t := by
      intro j
      rw [smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ ha]
      congr 2
      field_simp
    simp only [h2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum, h1, hc]
    simp
end IsobaricSumTheory.Qb
end
end
section
open Filter Topology
noncomputable section
namespace IsobaricSumTheory
namespace Qb
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem local_span [CompleteSpace E] {ι : Type} {μ : ι → ℂ → E →L[ℂ] ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : FT μ U)
    {t₀ : ℂ} (ht₀ : t₀ ∈ U) : ∃ (r : ℝ) (n : ℕ) (g : Fin n → ℂ → E), 0 < r ∧ Metric.ball t₀ r ⊆ U ∧
      (∀ j, AnalyticOnNhd ℂ (g j) (Metric.ball t₀ r)) ∧
      ∀ t ∈ Metric.ball t₀ r, ∀ ψ, (∀ i, μ i t ψ = 0) → ∃ c : Fin n → ℂ, ψ = ∑ j, c j • g j t := by
  obtain ⟨S, V, hV, hS, hn, hev⟩ := hF t₀ ht₀
  have h1 : ∀ᶠ t in 𝓝 t₀, ‖S t‖ < 1 := hS.continuousAt.norm.eventually_lt continuousAt_const hn
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (((hU.eventually_mem ht₀).and h1).and (hS.eventually_analyticAt.and hev))
  let b := Module.finBasis ℂ V
  refine ⟨r, _, fun j t => Ring.inverse (1 - S t) (b j : E), hr, fun t ht => (hb t ht).1.1, fun j t ht => ?_,
    fun t ht ψ hψ => ?_⟩
  · have h2 : AnalyticAt ℂ Ring.inverse (1 - S t) := analyticAt_inverse (Units.oneSub (S t) (hb t ht).1.2)
    have h3 : AnalyticAt ℂ (fun t => 1 - S t) t := analyticAt_const.sub (hb t ht).2.1
    exact analyticAt_clm_apply₂ (AnalyticAt.comp (f := fun t => 1 - S t) h2 h3) analyticAt_const
  · let v : V := ⟨ψ - S t ψ, (hb t ht).2.2 ψ hψ⟩
    refine ⟨fun j => b.repr v j, ?_⟩
    have h4 : ∑ j, b.repr v j • (b j : E) = (1 - S t) ψ := by
      have := congrArg V.subtype (b.sum_repr v)
      rw [map_sum] at this
      exact this
    have h5 : IsUnit (1 - S t) := (Units.oneSub (S t) (hb t ht).1.2).isUnit
    simp only [← map_smul]
    rw [← map_sum, h4, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ h5]
    rfl

theorem left_inv [FiniteDimensional ℂ W] {ψ : W →L[ℂ] E} (h : Function.Injective ψ) :
    ∃ l : E →L[ℂ] W, l ∘L ψ = 1 := by
  let e := LinearEquiv.ofInjective (ψ : W →ₗ[ℂ] E) h
  obtain ⟨l, hl⟩ := (LinearMap.toContinuousLinearMap (e.symm : (ψ : W →ₗ[ℂ] E).range →ₗ[ℂ] W)).exist_extension_of_finiteDimensional_range
  refine ⟨l, ?_⟩
  ext x
  have := congrArg (fun A : (ψ : W →ₗ[ℂ] E).range →L[ℂ] W => A (e x)) hl
  simpa [e] using this.symm

theorem local_ext [CompleteSpace E] [FiniteDimensional ℂ W] {ι : Type} {μ : ι → ℂ → (W →L[ℂ] E) →L[ℂ] ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) U) (hF : FT μ U) {t₀ : ℂ} (ht₀ : t₀ ∈ U) :
    ∃ D ∈ 𝓝 t₀, ∀ a ∈ D, (∀ᶠ t in 𝓝[≠] a, ∃ ψ : W →L[ℂ] E, Function.Injective ψ ∧ ∀ i, μ i t ψ = 0) →
      ∃ (f : ℂ → W →L[ℂ] E) (l : E →L[ℂ] W), AnalyticAt ℂ f t₀ ∧
        ∀ᶠ t in 𝓝[≠] t₀, (l ∘L f t).det ≠ 0 ∧ ∀ i, μ i t (f t) = 0 := by
  obtain ⟨r, n, g, hr, hsub, hg, hsp⟩ := local_span hU hF ht₀
  have hD : IsPreconnected (Metric.ball t₀ r) := (convex_ball t₀ r).isPreconnected
  refine ⟨Metric.ball t₀ r, Metric.ball_mem_nhds _ hr, fun a ha hinj => ?_⟩
  have hmem : ∀ x ∈ Metric.ball t₀ r, ∀ᶠ t in 𝓝[≠] x, t ∈ Metric.ball t₀ r := fun x hx =>
    (Metric.isOpen_ball.eventually_mem hx).filter_mono nhdsWithin_le_nhds
  have hc := cramer hD μ (fun i => (hμ i).mono hsub) a ha Finset.univ g hg
    ((hmem a ha).mono fun t ht => hsp t ht)
  obtain ⟨s, ⟨hs, ψ, hψ, hψ0⟩, hs'⟩ := (((hmem a ha).and hinj).and hc).exists
  obtain ⟨f, hf, hfs, hf0⟩ := hs' ψ hψ0
  obtain ⟨l, hl⟩ := left_inv hψ
  have h0 := Metric.mem_ball_self (x := t₀) hr
  refine ⟨f, l, hf t₀ h0, ?_⟩
  have hd : AnalyticOnNhd ℂ (fun t => (l ∘L f t).det) (Metric.ball t₀ r) := fun t ht =>
    analyticAt_det₂ (analyticAt_clm_comp analyticAt_const (hf t ht))
  have hne : (l ∘L f s).det ≠ 0 := by
    rw [hfs, hl]
    simp [ContinuousLinearMap.det]
  filter_upwards [generic_ne hD hd hs hne t₀ h0, hmem t₀ h0] with t h1 h2 using ⟨h1, hf0 t h2⟩
end Qb
open Qb

theorem saturation_main : Q' := by
  intro E W _ _ _ _ _ _ ι μ U V hU hUc hμ hF hV hVn hVU hsol t₀ ht₀
  let A : Set ℂ := {a | ∀ᶠ t in 𝓝[≠] a, ∃ ψ : W →L[ℂ] E, Function.Injective ψ ∧ ∀ i, μ i t ψ = 0}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have h1 := eventually_nhdsNE_eventually_nhds_iff.2 ha
    have h2 : ∀ᶠ y in 𝓝[≠] a, y ∈ A := h1.mono fun y hy => hy.filter_mono nhdsWithin_le_nhds
    rw [← nhdsNE_sup_pure a]
    exact ⟨h2, ha⟩
  have hUA : U ⊆ A := by
    refine hUc.subset_of_closure_inter_subset hA ?_ ?_
    · obtain ⟨v, hv⟩ := hVn
      exact ⟨v, hVU hv, ((hV.eventually_mem hv).filter_mono nhdsWithin_le_nhds).mono hsol⟩
    · rintro x ⟨hx, hxU⟩
      obtain ⟨D, hD, h⟩ := local_ext hU hμ hF hxU
      obtain ⟨a, haD, haA⟩ := mem_closure_iff_nhds.1 hx D hD
      obtain ⟨f, l, -, hf⟩ := h a haD haA
      exact hf.mono fun t ht => ⟨f t, inj_of_det ht.1, ht.2⟩
  obtain ⟨D, hD, h⟩ := local_ext hU hμ hF ht₀
  obtain ⟨f, l, hf, hev⟩ := h t₀ (mem_of_mem_nhds hD) (hUA ht₀)
  have hd : AnalyticAt ℂ (fun t => (l ∘L f t).det) t₀ := analyticAt_det₂ (analyticAt_clm_comp analyticAt_const hf)
  have hnz : ¬ ∀ᶠ t in 𝓝 t₀, (l ∘L f t).det = 0 := fun h0 => by
    obtain ⟨t, h1, h2⟩ := (hev.and (h0.filter_mono nhdsWithin_le_nhds)).exists
    exact h1.1 h2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  obtain ⟨ψ, B, h1, h2, h3⟩ := saturate l t₀ u hu.continuousAt hu0 n f hf (hfu.filter_mono nhdsWithin_le_nhds)
  refine ⟨ψ, B, h1, h2, ?_⟩
  filter_upwards [h3, hev] with t h4 h5
  exact ⟨h4.1, h4.2 ▸ h5.2⟩
end IsobaricSumTheory
end
end
