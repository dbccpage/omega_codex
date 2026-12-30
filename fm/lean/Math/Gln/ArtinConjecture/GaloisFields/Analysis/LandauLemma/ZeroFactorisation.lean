import Mathlib.Analysis.Complex.JensenFormula
set_option autoImplicit false
open Complex Metric Filter Topology MeromorphicOn
noncomputable section
namespace ArtinGaloisProofs.landau

lemma frequently_mem_of_mem_codiscreteWithin {s U : Set ℂ} {z₀ : ℂ} (hU : U ∈ 𝓝 z₀) (h₀ : z₀ ∈ U)
    (hs : s ∈ codiscreteWithin U) : ∃ᶠ z in 𝓝[≠] z₀, z ∈ s := by
  rw [mem_codiscreteWithin] at hs
  have h1 := hs z₀ h₀
  rw [Filter.disjoint_principal_right] at h1
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U := mem_nhdsWithin_of_mem_nhds hU
  refine (Filter.Eventually.frequently ?_)
  filter_upwards [h1, h2] with z hz1 hz2
  by_contra hc
  exact hz1 ⟨hz2, hc⟩

theorem factor {f : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ r)) (hf1 : f z₀ = 1)
    (hM : ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ M) :
    ∃ (ρs : Multiset ℂ) (g : ℂ → ℂ), (∀ ρ ∈ ρs, ‖ρ - z₀‖ ≤ r / 2) ∧
      (ρs.card : ℝ) ≤ Real.log M / Real.log 2 ∧
      AnalyticOnNhd ℂ g (closedBall z₀ r) ∧ (∀ z ∈ closedBall z₀ (r / 2), g z ≠ 0) ∧
      ∀ z ∈ closedBall z₀ r, f z = (ρs.map fun ρ => z - ρ).prod * g z := by
  classical
  set U := closedBall z₀ r with hUdef
  set V := closedBall z₀ (r / 2) with hVdef
  have hz₀U : z₀ ∈ U := mem_closedBall_self hr.le
  have hVU : V ⊆ U := closedBall_subset_closedBall (by linarith)
  have hf0 : f z₀ ≠ 0 := by rw [hf1]; exact one_ne_zero
  have hM1 : 1 ≤ M := by simpa [hf1] using hM z₀ hz₀U
  set D := divisor f U with hD
  set D₁ := divisor f V with hD₁
  have hfV : AnalyticOnNhd ℂ f V := hf.mono hVU
  have hDnn : ∀ u, 0 ≤ D u := fun u => hf.divisor_nonneg u
  have hD₁nn : ∀ u, 0 ≤ D₁ u := fun u => hfV.divisor_nonneg u
  have hDD₁ : ∀ u ∈ V, D₁ u = D u := by
    intro u hu
    rw [hD₁, hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hfV hu,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hf (hVU hu)]
  have hD₁out : ∀ u ∉ V, D₁ u = 0 := fun u hu =>
    Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have hDfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hD₁fin : D₁.support.Finite := D₁.finiteSupport (isCompact_closedBall _ _)
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    have h0 : meromorphicOrderAt f z₀ ≠ ⊤ := by
      rw [(hf z₀ hz₀U).meromorphicOrderAt_eq, (hf z₀ hz₀U).analyticOrderAt_eq_zero.mpr hf0]
      simp
    exact meromorphicOrderAt_ne_top_of_isPreconnected hf.meromorphicOn
      (convex_closedBall z₀ r).isPreconnected hz₀U u.2 h0
  obtain ⟨g₀, hg₀an, hg₀ne, hg₀eq⟩ := hf.meromorphicOn.extract_zeros_poles hord hDfin
  set d₂ : ℂ → ℤ := fun u => D u - D₁ u with hd₂
  have hd₂nn : ∀ u, 0 ≤ d₂ u := by
    intro u
    by_cases hu : u ∈ V
    · simp [hd₂, hDD₁ u hu]
    · simp [hd₂, hD₁out u hu, hDnn u]
  have hd₂V : ∀ u ∈ V, d₂ u = 0 := by intro u hu; simp [hd₂, hDD₁ u hu]
  have hd₂fin : d₂.HasFiniteSupport := by
    refine (hDfin.union hD₁fin).subset ?_
    intro u hu
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hu (by simp [hd₂, hc.1, hc.2])
  set T := hD₁fin.toFinset with hT
  set ρs : Multiset ℂ := T.val.bind (fun u => Multiset.replicate (D₁ u).toNat u) with hρs
  set G : ℂ → ℂ := fun z => (∏ᶠ u, (z - u) ^ d₂ u) * g₀ z with hG
  have hprod : ∀ z, (ρs.map fun ρ => z - ρ).prod = ∏ u ∈ T, (z - u) ^ (D₁ u).toNat := by
    intro z
    rw [hρs, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp [Multiset.map_replicate, Multiset.prod_replicate]
  have hsplit : ∀ z, (∏ᶠ u, (z - u) ^ D u) = (ρs.map fun ρ => z - ρ).prod * ∏ᶠ u, (z - u) ^ d₂ u := by
    intro z
    have e : ∀ u, (z - u) ^ (D u) = (z - u) ^ (D₁ u) * (z - u) ^ (d₂ u) := by
      intro u
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hD₁nn u)
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (hd₂nn u)
      have hDu : D u = ((a + b : ℕ) : ℤ) := by
        have : D u = D₁ u + d₂ u := by simp [hd₂]
        rw [this, ha, hb]; push_cast; ring
      rw [hDu, ha, hb, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    rw [finprod_congr e, finprod_mul_distrib]
    · congr 1
      rw [hprod z, finprod_eq_prod_of_mulSupport_subset (s := T)]
      · refine Finset.prod_congr rfl ?_
        intro u _
        rw [← zpow_natCast, Int.toNat_of_nonneg (hD₁nn u)]
      · intro u hu
        simp only [Function.mem_mulSupport] at hu
        rw [hT, Set.Finite.coe_toFinset, Function.mem_support]
        intro h0; exact hu (by rw [h0]; simp)
    · refine hD₁fin.subset ?_
      intro u hu
      simp only [Function.mem_mulSupport] at hu
      intro h0; exact hu (by rw [h0]; simp)
    · refine hd₂fin.subset ?_
      intro u hu
      simp only [Function.mem_mulSupport] at hu
      intro h0; exact hu (by rw [h0]; simp)
  have hGan : AnalyticOnNhd ℂ G U := by
    intro z hz
    have h := Function.FactorizedRational.analyticAt (d := d₂) (x := z) (hd₂nn z)
    rw [Function.FactorizedRational.finprod_eq_fun hd₂fin] at h
    exact h.mul (hg₀an z hz)
  have hPan : AnalyticOnNhd ℂ (fun z => (ρs.map fun ρ => z - ρ).prod * G z) U := by
    intro z hz
    have hfun : (fun z => (ρs.map fun ρ => z - ρ).prod) = fun z => ∏ u ∈ T, (z - u) ^ (D₁ u).toNat :=
      funext hprod
    have h1 : AnalyticAt ℂ (fun z => ∏ u ∈ T, (z - u) ^ (D₁ u).toNat) z := by fun_prop
    rw [← hfun] at h1
    exact h1.mul (hGan z hz)
  have heq : Set.EqOn f (fun z => (ρs.map fun ρ => z - ρ).prod * G z) U := by
    refine hf.eqOn_of_preconnected_of_frequently_eq hPan (convex_closedBall _ _).isPreconnected hz₀U ?_
    refine frequently_mem_of_mem_codiscreteWithin (s := {z | f z = (ρs.map fun ρ => z - ρ).prod * G z})
      (closedBall_mem_nhds z₀ hr) hz₀U ?_
    filter_upwards [hg₀eq] with z hz
    rw [Function.FactorizedRational.finprod_eq_fun hDfin] at hz
    simp only [Pi.smul_apply', smul_eq_mul] at hz
    simp only [hz, hsplit z, hG]
    ring
  refine ⟨ρs, G, ?_, ?_, hGan, ?_, fun z hz => heq hz⟩
  · intro ρ hρ
    rw [hρs, Multiset.mem_bind] at hρ
    obtain ⟨u, hu, hρu⟩ := hρ
    rw [Multiset.eq_of_mem_replicate hρu]
    have hu' : u ∈ D₁.support := by simpa [hT] using hu
    have := D₁.supportWithinDomain hu'
    simpa [hVdef, dist_eq_norm] using this
  · have ha : |r| = r := abs_of_pos hr
    have ha2 : |r / 2| = r / 2 := abs_of_pos (by linarith)
    have hj := AnalyticOnNhd.sum_divisor_le (f := f) (c := z₀) (r := r / 2) (R := r) (M := M)
      (by rw [ha2]; linarith) (by rw [ha, ha2]; linarith) hM1 (by rw [ha]; exact hf) hf0
      (fun z hz => hM z (sphere_subset_closedBall (by rwa [ha] at hz)))
    rw [ha2, hf1] at hj
    have h2 : r / (r / 2) = 2 := by field_simp
    rw [h2] at hj
    simp only [norm_one, div_one] at hj
    have hc : (ρs.card : ℤ) = ∑ᶠ u, D₁ u := by
      rw [finsum_eq_sum_of_support_subset (s := T) _ (by simp [hT])]
      have hcard : ρs.card = ∑ u ∈ T, (D₁ u).toNat := by
        rw [hρs, Multiset.card_bind, Finset.sum_eq_multiset_sum]
        simp
      rw [hcard]
      push_cast
      refine Finset.sum_congr rfl ?_
      intro u _
      exact Int.toNat_of_nonneg (hD₁nn u)
    have : (ρs.card : ℝ) = ((∑ᶠ u, D₁ u : ℤ) : ℝ) := by exact_mod_cast hc
    rw [this]; exact hj
  · intro z hz
    simp only [hG]
    refine mul_ne_zero ?_ (hg₀ne ⟨z, hVU hz⟩)
    have h := Function.FactorizedRational.ne_zero (d := d₂) (hd₂V z hz)
    rwa [Function.FactorizedRational.finprod_eq_fun hd₂fin] at h

end ArtinGaloisProofs.landau
