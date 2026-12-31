import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

namespace ArtinAllFieldsLemmas.KatzNormRelation

lemma eq_of_far {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, f s = g s) : f = g := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 h)
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((R + 1 : ℝ) : ℂ)) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) ?_
  have hopen : {s : ℂ | R < s.re} ∈ 𝓝 ((R + 1 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [hopen] with s hs
  exact hR s.re (le_of_lt hs) s rfl

end ArtinAllFieldsLemmas.KatzNormRelation

theorem ArtinAllFieldsProofs.Z.A.headNormJoin_holds : ArtinAllFieldsProofs.Z.A.HeadNormJoin := by
  intro hP hV hD hE p _ ι E _ _ ιE hs K _ _ _ S hS w hw Θ Θ' hΘ hΘ' π hπ y hy
  obtain ⟨c₁, -, t₁⟩ := hP K S
  obtain ⟨c₂, -, t₂⟩ := hP K (insert w S)
  refine hD p ι E ιE hs K S hS _ _ fun χ k hc hk => ?_
  obtain ⟨hk', hrange, hev⟩ := hE p ι E ιE hs K S hS w hw π hπ y hy χ k hc hk
  obtain ⟨-, hmul, hadd, hneg, hone, hof, hpush⟩ :=
    hV p (ArtinAllFieldsProofs.Z.Gal K S) (ArtinAllFieldsProofs.Z.Gal K (insert w S)) χ hc
  have hc' : ArtinAllFieldsProofs.Z.Cont (χ.comp π.toMonoidHom) := hc.comp π.continuous_toFun
  obtain ⟨F, hF, hFe, hFv⟩ := hΘ χ k hc hk
  obtain ⟨F', hF', hFe', hFv'⟩ := hΘ' _ k hc' hk'
  set a : ℂ := ArtinAllFieldsProofs.Z.inv ι (χ (ArtinAllFieldsProofs.Z.cls K S y)) with ha_def
  have ha : ι a = (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) := by
    obtain ⟨x, hx⟩ := hrange
    exact Classical.epsilon_spec (p := fun z : ℂ => ι z = (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p])) ⟨x, hx⟩
  have hN : (ArtinAllFieldsProofs.Z.nrm K w : ℂ) ≠ 0 := by
    simpa [ArtinAllFieldsProofs.Z.nrm, Ideal.absNorm_eq_zero_iff] using w.ne_bot
  have hG : Differentiable ℂ fun s : ℂ => (1 - a * (ArtinAllFieldsProofs.Z.nrm K w : ℂ) ^ (-s)) * F s :=
    ((differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hN)))).mul hF
  have heq : F' = fun s : ℂ => (1 - a * (ArtinAllFieldsProofs.Z.nrm K w : ℂ) ^ (-s)) * F s :=
    ArtinAllFieldsLemmas.KatzNormRelation.eq_of_far hF' hG (by
      filter_upwards [hFe, hFe', hev] with s h1 h2 h3
      rw [h2, h3, h1])
  have h0 : F' 0 = (1 - a) * F 0 := by simp [heq]
  have hsub : ArtinAllFieldsProofs.Z.val (1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) (ArtinAllFieldsProofs.Z.cls K S y)) χ
      = 1 - (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) := by
    rw [sub_eq_add_neg (G := ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (ArtinAllFieldsProofs.Z.Gal K S)), hadd, hneg, hone, hof, ← sub_eq_add_neg]
  rw [hpush, hFv', h0, hmul, hsub, hFv, map_mul, map_sub, map_one, ha]
  ring
