import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Cohomology
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.WeilTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part12

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open NumberField Filter ProPGrothendieck

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]

theorem exists_of_mem_span {k V Γ : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Γ → Module.End k V) (S : Set (Module.End k V)) {s : Set (Γ → k)}
    (hs : ∀ f ∈ s, ∃ B ∈ Submodule.span (⊥ : Subfield k) S,
      ∀ γ, Commute B (ρ γ) ∧ f γ = LinearMap.trace _ _ (B * ρ γ))
    {f : Γ → k} (hf : f ∈ Submodule.span ℚ s) : ∃ B ∈ Submodule.span (⊥ : Subfield k) S,
      ∀ γ, Commute B (ρ γ) ∧ f γ = LinearMap.trace _ _ (B * ρ γ) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hs f h
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨B, hB, h⟩, B', hB', h'⟩ := And.intro hf hg
    exact ⟨B + B', add_mem hB hB', fun γ =>
      ⟨(h γ).1.add_left (h' γ).1, by simp [add_mul, (h γ).2, (h' γ).2]⟩⟩
  | smul c f _ hf =>
    obtain ⟨B, hB, h⟩ := hf
    exact ⟨(c : k) • B, Submodule.smul_mem _ (c : (⊥ : Subfield k)) hB, fun γ =>
      ⟨(h γ).1.smul_left _, by simp [(h γ).2, Rat.smul_def]⟩⟩

theorem correspondence_trace_of_mem_span {k Γ : Type} [Field k] [Algebra K k] [IsAlgClosure K k] [Group Γ]
    [TopologicalSpace Γ] [MeasureValuedCocycles.Pf Γ] {π : Γ →* k ≃ₐ[K] k} (hc : Continuous π)
    (ho : IsOpen (π.range : Set (k ≃ₐ[K] k))) {f : Γ → ℂ_[ℓ]}
    (hf : f ∈ Submodule.span ℚ {f : Γ → ℂ_[ℓ] | MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun γ => ⇑(π γ)) f}) :
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun γ => ⇑(π γ)) f := by
  obtain ⟨s, hs, hf⟩ := Submodule.mem_span_finite_of_mem_span hf
  obtain ⟨F, _, _, _, r, C, ρ, hC, hB⟩ := (MonodromyTensorLemmas.V.unionsOfCurves_holds ℓ K k Γ π hc ho).2 s fun f h => hs h
  obtain ⟨B, hB, h⟩ := exists_of_mem_span (fun γ => ρ γ) (AbsoluteGenusZero.CurveCorrespondenceOperators ℓ C) hB hf
  exact ⟨F, _, _, ‹_›, r, C, _, B, hC, hB, h⟩

theorem dense_frobenius (density : Step.Density) (chebotarev : Step.Chebotarev) {S : Set (Place K)}
    (hS : S.HasDirichletDensity 1) {P : Place K → Prop} (hP : ∀ᶠ v in cofinite, P v) :
    Dense {σ : GaloisGroup K | ∃ v ∈ {v ∈ S | P v}, IsFrobenius v σ} := by
  refine chebotarev K _ (density.dirichlet K K S _ hS (hP.mono ?_))
  rintro w hw ⟨v, hv, h⟩
  obtain rfl : v = w := IsDedekindDomain.HeightOneSpectrum.ext (h.over.trans (by ext; rfl))
  exact ⟨hv, hw⟩

theorem correspondenceTraces (density : Step.Density) (chebotarev : Step.Chebotarev)
    (rational : RationalCombination) (cohomology : CohomologyTrace) {X : Extension K}
    (hX : X.IsHyperbolic) (hA : X.Abelian ℓ)
    (hD : ∀ Y : X.Level, Y.goodPlaces.HasDirichletDensity 1) :
    MonodromyTensorLemmas.MonodromyClauseRelation (fun v c d f _ => (v ∨ c) ∧ (d ∨ f)) ℓ X.inertiaSets X.Δ.subtype X.proj := by
  intro R O Γ H η ϖ hO hΓ hH hϖ hη
  obtain ⟨Y, rfl⟩ := X.exists_level R
  obtain ⟨V⟩ := hX.nonempty_layer Y ℓ
  obtain rfl : ϖ = fun γ => ⇑(Γ.subtype γ) := funext hϖ
  have hrange : Y.restrict.range = Γ := by
    ext σ
    simp only [hΓ, MonoidHom.mem_range, Y.surjective.exists, Y.restrict_proj]
    exact ⟨fun ⟨r, h⟩ => ⟨r, r.2, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
  obtain ⟨e, he⟩ : ∃ e : GaloisGroup Y.L ≃* Γ, ∀ σ, (e σ).1 = Y.restrict σ :=
    ⟨(MonoidHom.ofInjective Y.restrict_injective).trans (.subgroupCongr hrange), fun _ => rfl⟩
  have hconj (σ : GaloisGroup Y.L) : (Γ.subtype (e σ)).toRingEquiv =
      Y.τ.toRingEquiv.symm.trans (σ.toRingEquiv.trans Y.τ.toRingEquiv) := by
    rw [Subgroup.subtype_apply, he]; rfl
  have hopen : IsOpen (Γ : Set (GaloisGroup K)) := hrange ▸ Y.isOpenEmbedding_restrict.isOpen_range
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen hopen).isCompact
  have : MeasureValuedCocycles.Pf Γ := {}
  have ho : IsOpen (Γ.subtype.range : Set (GaloisGroup K)) := by rwa [Subgroup.range_subtype]
  obtain ⟨f, hf, hfrob⟩ := rational Y.L _ Y.τ.toRingEquiv ℓ _ V.ρ (hA Y V)
  have hℓ : ∀ᶠ v : Place Y.L in cofinite, (ℓ : 𝓞 Y.L) ∉ v.asIdeal :=
    (Ideal.finite_factors (I := .span {(ℓ : 𝓞 Y.L)})
      (by simpa using (Fact.out : ℓ.Prime).ne_zero)).subset fun v hv => by simpa using hv
  let twist : (GaloisGroup Y.L → ℚ_[ℓ]) →+ Γ → ℂ_[ℓ] := .mk' (fun f γ => algebraMap ℚ_[ℓ] ℂ_[ℓ]
    (f (e.symm γ) / ((cyclotomicCharacter _ ℓ (Γ.subtype γ).toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ])))
    fun f g => funext fun γ => by simp only [Pi.add_apply, add_div, map_add]
  refine ⟨twist f, _, ?_, .inr ?_, .inl (e.surjective.denseRange.dense_image ?_
    (dense_frobenius density chebotarev (hD Y) (hfrob.and hℓ)))⟩
  · rintro _ ⟨σ, ⟨v, ⟨⟨P, hW, hP⟩, hfv, hv⟩, hσ⟩, rfl⟩
    obtain ⟨t, ht, ht'⟩ := trace_inv_of_weil V.ρ hW (hP ℓ V hv).2 hσ
    obtain ⟨r, rfl⟩ := Y.surjective σ
    obtain ⟨_, -, h⟩ := V.exists_equiv_cohomology hX O (fun x => by rw [hO]; rfl) H hH
    rw [(h r _ fun l x y => hη r r.2 _ l x y (by rw [he, Y.restrict_proj])).2]
    change _ = algebraMap ℚ_[ℓ] ℂ_[ℓ] (f (e.symm (e _)) / _)
    rw [e.symm_apply_apply, hfv _ hσ t ht, hconj, cyclotomicCharacter_frobenius _ hv hσ,
      PadicInt.coe_natCast, ← ht']
    exact (AddMonoidHom.map_trace (algebraMap ℚ_[ℓ] ℂ_[ℓ]) _).symm
  · refine correspondence_trace_of_mem_span (π := Γ.subtype) continuous_subtype_val ho (Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span twist.toRatLinearMap hf))
    rintro _ ⟨g, ⟨C, w, b, φ, N, hr, hb, hφ, hN, h⟩, rfl⟩
    refine cohomology ℓ K _ Γ Γ.subtype (fun γ => g (e.symm γ)) continuous_subtype_val ho
      ⟨C, w, b, φ, N, hr, hb, hφ, hN, e.surjective.forall.2 fun σ => ?_⟩
    beta_reduce
    rw [hconj, e.symm_apply_apply]
    exact h σ
  · exact continuous_induced_rng.2 (Y.isOpenEmbedding_restrict.continuous.congr fun σ => (he σ).symm)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
