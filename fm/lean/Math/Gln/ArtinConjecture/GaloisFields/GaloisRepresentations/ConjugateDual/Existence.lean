import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.NearlyEquivalentFormsConductor
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_b41

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem wOf_bar (p : (ArtinGalois.PW.places k).P) :
    ArtinGalois.PW.wOf (ArtinGalois.AW.Places.bar p) = ArtinGalois.PW.conjOf (ArtinGalois.PW.wOf p) ∧ ArtinGalois.AW.Places.deg (ArtinGalois.AW.Places.bar p) = ArtinGalois.AW.Places.deg p := by
  obtain ⟨⟨v, s, m⟩, hp⟩ := p
  by_cases hs : (ArtinGalois.PW.places k).split v
  · have hb : ArtinGalois.AW.Places.bar (⟨(v, s, m), hp⟩ : (ArtinGalois.PW.places k).P) = ⟨(v, !s, m), fun _ => hs⟩ := dif_pos hs
    rw [hb]
    refine ⟨?_, rfl⟩
    unfold ArtinGalois.PW.wOf
    cases s <;> simp [ArtinGaloisProofs.g1true.conjOf_conjOf]
  · have hb : ArtinGalois.AW.Places.bar (⟨(v, s, m), hp⟩ : (ArtinGalois.PW.places k).P) = ⟨(v, s, m), hp⟩ := dif_neg hs
    rw [hb]
    refine ⟨?_, rfl⟩
    have hc : ArtinGalois.PW.conjOf v.1 = v.1 := not_not.1 hs
    have hs' : s = false := by
      cases s
      · rfl
      · exact absurd (hp rfl) hs
    subst hs'
    unfold ArtinGalois.PW.wOf
    simp [hc]

theorem starEx (hg : ArtinGalois.AutomorphicHeckeAnalysis.GalConj) (hd : ArtinGalois.AutomorphicHeckeAnalysis.ComplexConjugateFormExists) : ArtinGalois.AutomorphicHeckeAnalysis.StarEx := by
  intro hT hct hone hnp hpe hip haw k _ _ f
  obtain ⟨h, hn1, hc1, hr1, ha1⟩ := hg hT hone hnp hpe hip haw k f
  obtain ⟨g, hn2, hc2, hr2, ha2⟩ := hd hT hct hnp k h
  refine ⟨g, hn2.trans hn1, hc2.trans hc1, ?_, (ha2.and ha1).mono fun w hw m hm => by rw [hw.1 m hm, hw.2 m hm]⟩
  funext p
  obtain ⟨e1, e2⟩ := wOf_bar p
  unfold ArtinGalois.AW.Places.st ArtinGalois.PW.normalizedPowerSumDatum
  rw [hr2, hr1, e1, e2, ArtinGaloisProofs.g1true.absNorm_conjOf, map_div₀, Complex.conj_ofReal, map_multiset_sum,
    Multiset.map_map, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun z _ => by simp [Complex.star_def, map_pow]

end
end ArtinGaloisProofs.a12_b41
