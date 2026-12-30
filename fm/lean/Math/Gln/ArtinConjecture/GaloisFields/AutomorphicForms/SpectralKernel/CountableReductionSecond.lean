import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocallyConstantFibres
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex TopologicalSpace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralRelationsReduction
open LocalCorrespondence (lf)

theorem fib {G M : Type} [DecidableEq G] [AddCommMonoid M] [Module ℂ M] (s : Finset G) (ρ : G → G) (c : G → ℂ) (Ψ : G → M) :
    ∑ g ∈ s, c g • Ψ (ρ g) = ∑ d ∈ s.image ρ, (∑ g ∈ s.filter (fun g => ρ g = d), c g) • Ψ d := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem ρ hg)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [(Finset.mem_filter.1 hg).2]

theorem countableAnnihilatorReduction_holds : CountableAnnihilatorReduction := by
  intro k _ _ r T w
  have : SecondCountableTopology ((lf w.1).G r) := scG w.1 r
  have := secondCountableTopology_localProduct T r
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense ((lf w.1).G r)
  let Q : Set (Subgroup ((lf w.1).G r) × Finset ((lf w.1).G r) × (GT T r → ℂ)) :=
    {q | IsOpen (q.1 : Set ((lf w.1).G r)) ∧ IsCompact (q.1 : Set ((lf w.1).G r)) ∧ IsLocallyConstant q.2.2 ∧
      HasCompactSupport q.2.2 ∧ (∀ z, ∀ u ∈ q.1, q.2.2 (z * Pi.mulSingle w u) = q.2.2 z) ∧
      (↑q.2.1 : Set ((lf w.1).G r)) ⊆ D ∧ ∃ U : Set (GT T r), IsOpen U ∧ IsCompact U ∧ q.2.2 = U.indicator 1}
  refine ⟨Q, ?_, fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩, ?_⟩
  · have h𝒱 : {V : Subgroup ((lf w.1).G r) | IsOpen (V : Set ((lf w.1).G r)) ∧ IsCompact (V : Set ((lf w.1).G r))}.Countable :=
      (cpt_open_countable ((lf w.1).G r)).preimage SetLike.coe_injective
    have h𝒮 : {s : Finset ((lf w.1).G r) | (↑s : Set ((lf w.1).G r)) ⊆ D}.Countable := by
      refine Set.Countable.mono ?_ ((Set.countable_ofPred_finite_subset hDc).preimage Finset.coe_injective)
      intro s hs
      exact ⟨s.finite_toSet, hs⟩
    refine (((h𝒱.prod (h𝒮.prod (cpt_open_countable (GT T r)))).image
      (fun p : Subgroup ((lf w.1).G r) × Finset ((lf w.1).G r) × Set (GT T r) => (p.1, p.2.1, p.2.2.indicator (1 : GT T r → ℂ)))).mono ?_)
    rintro ⟨V, s, f⟩ ⟨hVo, hVc, -, -, -, hsD, U, hUo, hUc, rfl⟩
    exact ⟨(V, s, U), ⟨⟨hVo, hVc⟩, hsD, hUo, hUc⟩, rfl⟩
  intro σ' K hQ V h s c hVo hVc hlc hcs hinv hc
  have hrep : ∀ g : (lf w.1).G r, ∃ d, d ∈ D ∧ g⁻¹ * d ∈ V := by
    intro g
    have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (V : Set ((lf w.1).G r))) := hVo.preimage (continuous_const_mul _)
    obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty _ ho ⟨g, by simp [one_mem]⟩
    exact ⟨d, hd2, hd1⟩
  choose ρ hρD hρV using hrep
  have hdec : ∀ g : (lf w.1).G r, ρ g = g * (g⁻¹ * ρ g) := fun g => by group
  have hσ : ∀ g (y : σ'.V), (∀ u ∈ V, σ'.π u y = y) → σ'.π (ρ g) y = σ'.π g y := by
    intro g y hy
    rw [hdec g, map_mul, Module.End.mul_apply, hy _ (hρV g)]
  have hh : ∀ (g : (lf w.1).G r) (z : GT T r), h (z * Pi.mulSingle w (ρ g)) = h (z * Pi.mulSingle w g) := by
    intro g z
    rw [hdec g, Pi.mulSingle_mul, ← mul_assoc, hinv _ _ (hρV g)]
  set s₀ := s.image ρ with hs₀
  set c₀ : (lf w.1).G r → ℂ := fun d => ∑ g ∈ s.filter (fun g => ρ g = d), c g with hc₀def
  have hc₀ : ∀ y : σ'.V, (∀ u ∈ V, σ'.π u y = y) → ∑ d ∈ s₀, c₀ d • σ'.π d y = 0 := by
    intro y hy
    show ∑ d ∈ s.image ρ, (∑ g ∈ s.filter (fun g => ρ g = d), c g) • σ'.π d y = 0
    rw [← fib s ρ c (fun d => σ'.π d y)]
    simp only [hσ _ y hy]
    exact hc y hy
  have hfun : (fun z : GT T r => ∑ g ∈ s, c g * h (z * Pi.mulSingle w g)) =
      fun z : GT T r => ∑ d ∈ s₀, c₀ d * h (z * Pi.mulSingle w d) := by
    funext z
    have e := fib s ρ c (fun d => h (z * Pi.mulSingle w d))
    simp only [smul_eq_mul, hh] at e
    rw [e]
  obtain ⟨F, hF0, hFh⟩ := lc_decomp hlc hcs
  have hfun2 : (fun z : GT T r => ∑ d ∈ s₀, c₀ d * h (z * Pi.mulSingle w d)) =
      ∑ v ∈ F, v • fun z : GT T r => ∑ d ∈ s₀, c₀ d * (h ⁻¹' {v}).indicator 1 (z * Pi.mulSingle w d) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFh, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hfun, hfun2, map_sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [map_smul]
  obtain ⟨hUo, hUc, hUlc, hUcs⟩ := fiber_props hlc hcs (hF0 v hv)
  have hmem : (V, s₀, (h ⁻¹' {v}).indicator (1 : GT T r → ℂ)) ∈ Q := by
    refine ⟨hVo, hVc, hUlc, hUcs, fun z u hu => ?_, ?_, h ⁻¹' {v}, hUo, hUc, rfl⟩
    · show (h ⁻¹' {v}).indicator 1 (z * Pi.mulSingle w u) = (h ⁻¹' {v}).indicator 1 z
      have e := hinv z u hu
      simp [Set.indicator_apply, e]
    · intro d hd
      rw [hs₀, Finset.coe_image] at hd
      obtain ⟨g, -, rfl⟩ := hd
      exact hρD g
  rw [hQ _ hmem c₀ hc₀, smul_zero]

end ArtinGaloisProofs.SpectralMeasureRelations
