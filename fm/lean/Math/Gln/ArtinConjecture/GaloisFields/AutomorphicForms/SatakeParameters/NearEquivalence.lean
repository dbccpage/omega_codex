import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.CuspidalVectors
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NearFormParameters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicParameterComparison

theorem nearPar (L : Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) : ArtinGalois.BaseChangeIntermediate.NearPar := by
  intro a ε r hr F _ _ f φ hOf
  obtain ⟨n, fin, re, co, dimR, dimC, unr⟩ := φ
  obtain ⟨h, π, ψ, hR, hRec, hX⟩ := hOf
  have h' : f.n = n := h
  subst h'
  have hI : ∀ v, (fin v).Iso (ψ.fin v) := hX.1
  have hs : Sph f.φ := hR.2.2.mono fun u hu => hu.elim fun b hb => ⟨b, hb.1⟩
  have hall : ∀ u b, RamanujanSelberg.Sat u f.φ b → π.HasSatakeParameters u b := fun u b hb =>
    satake_of_mem_span L L2 f π hR (self_mem_span_of_spherical₂ f hs) f.cusp.ne hb
  have SL := L.ck.2.1.2.2.1 a ε r hr F f.n π ψ hRec.1
  obtain ⟨hcf, hsph, f0, hf0, hf00, hf0s⟩ := (L.ck.1.2.1 F).1 f.n π hR.1 hR.2.1
  have hf0sp : f0 ∈ SatakeSpan f.φ :=
    Submodule.subset_span ⟨hs, hcf f0 hf0 hf00, Eventually.of_forall fun u b hb => hf0s u b (hall u b hb)⟩
  refine ⟨fun g hg hN => ?_, fun v b hb => ?_, fun v => ⟨fun hU => ?_, fun hU => ?_⟩, ?_⟩
  · have hfg := near_sat f g hs hg hN
    have : Infinite (RamanujanSelberg.Pl F) := ArtinGaloisProofs.e_e51.infinite_places₄ F
    obtain ⟨v, b, hb1, hb2⟩ := hfg.exists
    have hgn : g.n = f.n := hb2.1.symm.trans hb1.1
    obtain ⟨gn, gpos, gφ, gc⟩ := g
    simp only at hgn
    subst hgn
    refine ⟨rfl, π, ψ, ⟨hR.1, hR.2.1, ?_⟩, hRec, hX⟩
    filter_upwards [hR.2.2, hfg] with u hu hu'
    obtain ⟨c, hc1, hc2⟩ := hu
    obtain ⟨d, hd1, hd2⟩ := hu'
    exact ⟨d, hd2, ArtinGaloisProofs.WeakTransferDataEquality.sat_unique f.cusp.ne hc1 hd1 ▸ hc2⟩
  · have hπ := hall v b hb
    refine ⟨unr_of_iso (iso_symm (hI v)) ((SL v).1.2 ⟨b, hπ⟩), fun Φ hΦ => ?_⟩
    rw [← charpoly_eq_of_iso₄ (hI v) Φ]
    exact (SL v).2 b hπ Φ hΦ
  · obtain ⟨b, hb⟩ := (SL v).1.1 (unr_of_iso (hI v) hU)
    exact ⟨hs, f0, hf0sp, hf00, b, hf0s v b hb⟩
  · obtain ⟨-, ψ', hψ', h0, b, hb⟩ := hU
    exact unr_of_iso (iso_symm (hI v)) ((SL v).1.2 ⟨b, satake_of_mem_span L L2 f π hR hψ' h0 hb⟩)
  · refine ⟨⟨f.n, f.pos, f0, hcf f0 hf0 hf00⟩, hsph.mono fun u hu => hu.elim fun b hb => ⟨b, hf0s u b hb⟩,
      ?_, fun v hU => ?_⟩
    · show ∀ᶠ v in cofinite, ∀ m, 0 < m → cuspFormDatum f v m = cuspFormDatum _ v m
      filter_upwards [hs] with v hv m _
      obtain ⟨b, hb⟩ := hv
      simp only [cuspFormDatum]
      rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f hb, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq ⟨f.n, f.pos, f0, hcf f0 hf0 hf00⟩ (hf0s v b (hall v b hb))]
    · obtain ⟨b, hb⟩ := (SL v).1.1 (unr_of_iso (hI v) hU)
      exact ⟨b, hf0s v b hb⟩

end ArtinGaloisProofs.NearFormParameters

theorem ArtinGalois.ComparisonReductions.nNearPar_holds : ArtinGalois.ComparisonReductions.NNearPar := by
  unfold ArtinGalois.ComparisonReductions.NNearPar ArtinGalois.LocalConstantReductions.NNearPar
  exact fun L2 L _ _ => ArtinGaloisProofs.NearFormParameters.nearPar L L2
