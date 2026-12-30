import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Topology
open IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity

section decomp
variable {K : Type} [Field K] [NumberField K] {Z : Type} [CommGroup Z] [TopologicalSpace Z] [T2Space Z]

theorem decomp (H : WeilDeligneTheory.IdeleGroup₄ K →* Z) (hc : Continuous H)
    (hR : ∀ v b, H (WeilDeligneTheory.F.atR v b) = 1) (hC : ∀ z, H ((1, z), 1) = 1)
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hU : ∀ v, v ∉ T → ∀ b : (v.adicCompletion K)ˣ, Valued.v (b : v.adicCompletion K) = 1 →
      H (WeilDeligneTheory.F.atI v b) = 1)
    (a : WeilDeligneTheory.IdeleGroup₄ K) (ha : ∀ v, v ∉ T → Valued.v (WeilDeligneTheory.evI v a : v.adicCompletion K) = 1) :
    H a = ∏ v ∈ T, H (WeilDeligneTheory.F.atI v (WeilDeligneTheory.evI v a)) := by
  have e1 : H a = H (1, a.2) := by
    conv_lhs => rw [WeilDeligneTheory.F.idele_eq_real_mul_complex_mul_finite₂ a]
    rw [map_mul, map_mul, map_prod, hC]
    simp [hR]
  rw [e1]
  refine tendsto_nhds_unique ((hc.tendsto _).comp (WeilDeligneTheory.F.tends_prod a)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with S hS
  rw [Function.comp_apply, map_prod]
  exact Finset.prod_subset hS fun v _ hv => hU v hv _ (ha v hv)
end decomp

section hecke
variable {k : DworkFamily.St.Fld} [NumberField k] {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [T2Space Z] {θ : ↥(CharactersWithLocalConditions.Gal k) →* Z}

theorem continuous_hecke₂ (h : Continuous θ) : Continuous (WeilDeligneTheory.hecke k θ) := by
  obtain ⟨F, hF, -, e⟩ := WeilDeligneTheory.F.hecke_lift h
  exact (hF.comp (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1).inv.congr fun a => (e a).symm

theorem hecke_principal (h : Continuous θ) (u : kˣ) : WeilDeligneTheory.hecke k θ (WeilDeligneTheory.principalIdele₄ k u) = 1 := by
  rw [WeilDeligneTheory.F.hecke_spec h _ 1 ((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 u), map_one, inv_one]

theorem hecke_complexPlaces (h : Continuous θ) (z : {w : NumberField.InfinitePlace k // w.IsComplex} → ℂˣ) :
    WeilDeligneTheory.hecke k θ ((1, z), 1) = 1 := (WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k h).2 z

theorem hecke_localReciprocity₃ (h : Continuous θ) (v : HeightOneSpectrum (𝓞 k)) (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (w : WeilDeligneTheory.WW k P) (g : CharactersWithLocalConditions.Gal k) (e : (g : DworkFamily.St.AbsGaloisRat) = w) :
    WeilDeligneTheory.hecke k θ (WeilDeligneTheory.F.atI v (WeilDeligneTheory.weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) = θ g :=
  WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity h v P hP ho w g _ e (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v _)

theorem hecke_unit_eq_one_of_unramified (h : Continuous θ) (v : HeightOneSpectrum (𝓞 k)) (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) (hun : ∀ g : CharactersWithLocalConditions.Gal k, (g : DworkFamily.St.AbsGaloisRat) ∈ DworkFamily.St.Ine P → θ g = 1)
    (b : (v.adicCompletion k)ˣ) (hb : Valued.v (b : v.adicCompletion k) = 1) :
    WeilDeligneTheory.hecke k θ (WeilDeligneTheory.F.atI v b) = 1 := by
  obtain ⟨g, hg, e⟩ := ArtinSoluble.CFT.inertiaReciprocity_surjective v P hP ho ⟨b, WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 hb⟩
  have h1 := ArtinSoluble.CFT.hecke_inertiaReciprocity h v P hP ho g hg
  rw [e, hun g hg] at h1
  rw [WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_unique (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v b) (WeilDeligneTheory.R.localIdele_spec v b)]
  exact h1

end hecke
end ArtinGaloisProofs.RamifiedPrimeReciprocity
